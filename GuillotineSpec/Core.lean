import GuillotineSpec.State
import Guillotine.Analysis
import Guillotine.U256
import Guillotine.Stack

open Guillotine

namespace GuillotineSpec
namespace Evm

/-! ### Execution context -/

/-- Dispatch policy selected for all frames in a transaction. -/
inductive Tier where
  | adaptive | tier0 | tier1
  /-- One opcode per step through the reference handlers, without the batched loop. -/
  | reference
  deriving Repr, DecidableEq, Inhabited

structure Ctx where
  tier : Tier := .adaptive
  blobHashes : Array Nat := #[]
  blockHash : Nat → Nat := fun _ => 0
  fork : Fork
  origin : Nat
  gasPrice : Nat
  coinbase : Nat
  timestamp : Nat
  number : Nat
  difficulty : Nat
  prevRandao : Nat
  gasLimit : Nat
  chainId : Nat
  baseFee : Nat
  blobBaseFee : Nat
  schedules : List ((Fork × Bytes) × ByteArray) := []

structure Frame where
  code : Bytes
  /-- Per-byte JUMPDEST and fusion table, allocated at the first taken jump. -/
  tags : ByteArray := ByteArray.empty
  /-- The table covers the whole code, so an unmarked destination is invalid. -/
  analyzed : Bool := false
  /-- Instrumented runs: the current region has been compiled. -/
  hot : Bool := false
  pc : Nat := 0
  gas : Nat
  /-- Last word is the top of the stack. -/
  stack : Stack := Stack.empty
  /-- Memory; its size is always a multiple of 32. -/
  memory : ByteArray := ByteArray.empty
  /-- Account whose storage and balance the frame acts on. -/
  address : Nat
  caller : Nat
  value : Nat
  calldata : Bytes
  isStatic : Bool
  returnData : Bytes := ByteArray.empty
  depth : Nat := 0

@[inline] def Frame.sp (fr : Frame) : Nat := fr.stack.size
@[inline] def Frame.word (fr : Frame) (n : Nat) := fr.stack.get (fr.sp - (n + 1))
@[inline] def Frame.arg (fr : Frame) (n : Nat) := (fr.word n).toNat
@[inline] def Frame.drop (fr : Frame) (n : Nat) := fr.stack.shrink (fr.sp - n)

inductive Status where
  | success | revert | failure | outOfFuel
  deriving Repr, BEq, DecidableEq

structure Outcome where
  status : Status
  gasLeft : Nat
  output : Bytes
  reason : String := ""

inductive Step where
  | next (fr : Frame) (st : State)
  | halt (o : Outcome) (st : State)
  | call (child : Frame) (cp : Nat) (parent : Frame) (outOff outLen : Nat) (st : State)

  | create (child : Frame) (cp : Nat) (parent : Frame) (address : Nat) (st : State)

/-- Flag word shared by the batched loop and the jump bookkeeping. -/
def Ctx.flags (ctx : Ctx) : UInt64 :=
  forkFlags ctx.fork ||| (match ctx.tier with | .adaptive => 16 | .tier1 => 32 | _ => 0)

@[inline] def Frame.flags (fr : Frame) (base : UInt64) : UInt64 :=
  if fr.analyzed then base ||| 64 else base

def stackLimit : Nat := 1024
def callDepthLimit : Nat := 1024
def addressMask : Nat := 2 ^ 160

/-! ### Memory -/

@[inline] def rangeEnd (off len : Nat) : Nat := if len = 0 then 0 else off + len

/-- Gas to make `[off, off + len)` addressable; a zero-length range never expands memory. -/
def rangeCost (mem : ByteArray) (off len : Nat) : Nat := Gas.memoryExpansionGas mem.size (rangeEnd off len)

/-- Grow memory to the 32-byte word boundary covering `endB`. -/
def memExtend (mem : ByteArray) (endB : Nat) : ByteArray :=
  let target := Gas.words endB * 32
  if target ≤ mem.size then mem else Bytes.appendZeros mem (target - mem.size)

def memRead (mem : ByteArray) (off len : Nat) : ByteArray :=
  if len = 0 then ByteArray.empty else mem.extract off (off + len)

def memWrite (mem : ByteArray) (off : Nat) (data : ByteArray) : ByteArray :=
  if data.size = 0 then mem else data.copySlice 0 mem off data.size

/-! ### Step helpers -/

@[inline] def failWith (st : State) (why : String) : Step :=
  .halt { status := .failure, gasLeft := 0, output := ByteArray.empty, reason := why } st

/-- Charge gas before publishing the new stack or program counter. -/
@[inline] def pushWord (fr : Frame) (st : State) (cost : Nat) (rest : Stack) (v : U256) : Step :=
  if fr.gas < cost then failWith st "out of gas"
  else if rest.size ≥ stackLimit then failWith st "stack overflow"
  else .next { fr with gas := fr.gas - cost, stack := rest.push v, pc := fr.pc + 1 } st

@[inline] def pushResult (fr : Frame) (st : State) (cost _popped : Nat) (rest : Stack) (v : Nat) : Step :=
  pushWord fr st cost rest (U256.ofNat v)

/-- Push a context value: no operands. -/
@[inline] def pushConst (fr : Frame) (st : State) (cost v : Nat) : Step := pushResult fr st cost 0 fr.stack v

/-- Finish a message call in the caller: return gas, copy output, push the success flag. -/
def resume (parent : Frame) (o : Outcome) (outOff outLen : Nat) : Frame :=
  let out := if o.status == .failure then ByteArray.empty else o.output
  let n := min outLen out.size
  let mem := if n = 0 then parent.memory else memWrite parent.memory outOff (out.extract 0 n)
  { parent with
    gas := parent.gas + o.gasLeft
    memory := mem
    returnData := out
    stack := parent.stack.push (if o.status == .success then 1 else 0) }

inductive CallKind where
  | call | callcode | delegatecall | staticcall
  deriving Repr, BEq, DecidableEq

/-- Move `value` from `src` to `dst`, creating `dst` when it does not exist. -/
def transfer (st : State) (src dst value : Nat) : State :=
  if value = 0 ∨ src = dst then st
  else
    let st1 := st.setBalance src (st.balance src - value)
    st1.setBalance dst (st1.balance dst + value)

end Evm
end GuillotineSpec
