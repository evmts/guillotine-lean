import GuillotineSpec.Core
import GuillotineSpec.Rlp
import Guillotine.Precompile

namespace GuillotineSpec.Evm
open Guillotine

def delegateTarget (f : Fork) (code : Bytes) : Option Nat :=
  if f.atLeast .prague && code.size == 23 && Bytes.getZ code 0 == 0xef &&
      Bytes.getZ code 1 == 1 && Bytes.getZ code 2 == 0 then
    some (Bytes.toNat (code.extract 3 23))
  else none

def delegatedCode (f : Fork) (s : State) (to : Nat) : Bytes :=
  if Gas.isPrecompile f to then ByteArray.empty else s.code to

def emptyOutcome (status : Status) (gas : Nat) : Outcome :=
  { status, gasLeft := gas, output := ByteArray.empty }

def openCall (fork : Fork) (st : State) (src dst value : Nat) : State :=
  let st := (transfer st src dst value).touch dst
  if !fork.atLeast .spuriousDragon && (st.account? dst).isNone then st.setAccount dst (some {})
  else st

def precompileOutcome (f : Fork) (target gas : Nat) (input : Bytes) : Option Outcome := do
  let (ok, left, out) ← Precompile.run f target gas input
  return { status := if ok then .success else .failure, gasLeft := left, output := out }

/-- Per EIP-7702 only one designation is followed. A designated precompile
    supplies empty code. The extra access charge belongs to the calling frame. -/
@[inline] def stepCallWith {α : Type} (finish : Step → Option Nat → α)
    (ctx : Ctx) (fr : Frame) (st : State) (kind : CallKind) : α := Id.run do
  let f := ctx.fork
  let hasValue := kind == .call || kind == .callcode
  let argc := if hasValue then 7 else 6
  if fr.sp < argc then return finish (failWith st "stack underflow") none
  let gasReq := fr.arg 0
  let target := fr.arg 1 % addressMask
  let value := if hasValue then fr.arg 2 else 0
  let inOff := fr.arg (argc-4)
  let inLen := fr.arg (argc-3)
  let outOff := fr.arg (argc-2)
  let outLen := fr.arg (argc-1)
  let memEnd := max (rangeEnd inOff inLen) (rangeEnd outOff outLen)
  let acc := st.account? target
  let mut cost := Gas.memoryExpansionGas fr.memory.size memEnd +
    Gas.callExtraGas f (kind == .call) (!st.isWarmAddr f target) (value != 0)
      acc.isSome (acc.getD {}).isEmpty
  let mut s := if Gas.hasAccessLists f then st.warmAddr target else st
  let code := (acc.getD {}).code
  let delegate := delegateTarget f code
  if let some addr := delegate then
    cost := cost + Gas.accountAccessCost f .call (!s.isWarmAddr f addr)
    s := s.warmAddr addr
  if fr.gas < cost then return finish (failWith s "out of gas") none
  if kind == .call && value != 0 && fr.isStatic then return finish (failWith s "write protection") none
  let available := fr.gas - cost
  let some fwd := Gas.callForwardedGas f available gasReq | return finish (failWith s "out of gas") none
  let childGas := fwd + Gas.callStipendFor (value != 0)
  let mem := memExtend fr.memory memEnd
  let input := memRead mem inOff inLen
  let parent := {fr with gas := available-fwd, memory := mem, stack := fr.drop argc, pc := fr.pc+1}
  -- Record the deduction before resume credits unused gas (including the stipend).
  let charged := some (cost + fwd)
  if fr.depth >= callDepthLimit || (hasValue && value > s.balance fr.address) then
    return finish (.next (resume parent (emptyOutcome .failure childGas) outOff outLen) s) charged
  let cp := s.checkpoint
  if kind == .call then s := openCall f s fr.address target value
  if kind == .staticcall then s := s.touch target
  if let some o := precompileOutcome f target childGas input then
    return finish (.next (resume parent o outOff outLen) (if o.status == .success then s else s.rollbackNested cp)) charged
  let childCode := match delegate with | some a => delegatedCode f s a | none => code
  if childCode.size == 0 then
    return finish (.next (resume parent (emptyOutcome .success childGas) outOff outLen) s) charged
  let child : Frame := {
    code := childCode, gas := childGas,
    address := if kind == .call || kind == .staticcall then target else fr.address,
    caller := if kind == .delegatecall then fr.caller else fr.address,
    value := if kind == .delegatecall then fr.value else value, calldata := input,
    isStatic := fr.isStatic || kind == .staticcall, depth := fr.depth + 1}
  return finish (.call child cp parent outOff outLen s) charged

/-- Specialization drops the trace-only charge in unobserved execution. -/
def stepCall (ctx : Ctx) (fr : Frame) (st : State) (kind : CallKind) : Step :=
  stepCallWith (fun result _ => result) ctx fr st kind

def createAddress (creator nonce : Nat) (init : Bytes) (salt : Option Nat) : Nat :=
  let preimage := match salt with
    | some k => (ByteArray.empty.push 0xff) ++ Bytes.ofNatBE creator 20 ++ Bytes.ofNatBE k 32 ++
                  Bytes.ofNatBE (Keccak.hashWord init) 32
    | none => Rlp.encode (.list [.str (Bytes.ofNatBE creator 20), .str (Bytes.ofNatMinimal nonce)])
  Keccak.hashWord preimage % addressMask

def collision (st : State) (addr : Nat) : Bool :=
  let a := (st.account? addr).getD {}
  a.nonce != 0 || a.code.size != 0 || (st.slotsOf addr).any (·.value != 0)

def createAccount (st : State) (fork : Fork) (sender addr value : Nat) : State :=
  let account : Account := {balance := st.balance addr, nonce := if fork.atLeast .spuriousDragon then 1 else 0}
  transfer ((st.setAccount addr (some account)).markCreated addr) sender addr value

def stepCreate (ctx : Ctx) (fr : Frame) (st : State) (salted : Bool) : Step := Id.run do
  let argc := if salted then 4 else 3
  if fr.sp < argc then return failWith st "stack underflow"
  if fr.isStatic then return failWith st "write protection"
  let value := fr.arg 0
  let off := fr.arg 1
  let len := fr.arg 2
  if (Gas.initcodeSizeLimit ctx.fork).any (len > ·) then return failWith st "initcode size"
  let cost := Gas.createGas ctx.fork len + rangeCost fr.memory off len +
    (if salted then 6 * Gas.words len else 0)
  if cost > fr.gas then return failWith st "out of gas"
  let mem := memExtend fr.memory (rangeEnd off len)
  let init := memRead mem off len
  let parent := {fr with memory := mem, gas := fr.gas-cost, pc := fr.pc+1, stack := fr.drop argc,
                         returnData := ByteArray.empty}
  let creator := (st.account? fr.address).getD {}
  if fr.depth >= callDepthLimit || creator.balance < value || creator.nonce >= 2^64 - 1 then
    return .next {parent with stack := parent.stack.push 0} st
  let addr := createAddress fr.address creator.nonce init (if salted then some (fr.arg 3) else none)
  let st := st.setAccount fr.address (some {creator with nonce := creator.nonce+1})
  let st := if Gas.hasAccessLists ctx.fork then st.warmAddr addr else st
  let fwd := if Gas.hasAllButOne64th ctx.fork then parent.gas-parent.gas/64 else parent.gas
  let parent := {parent with gas := parent.gas-fwd}
  if collision st addr then return .next {parent with stack := parent.stack.push 0} st
  let child : Frame := {
    code := init, gas := fwd, address := addr, caller := fr.address,
    value, calldata := ByteArray.empty, depth := fr.depth+1, isStatic := false}
  return .create child st.checkpoint parent addr (createAccount st ctx.fork fr.address addr value)

def depositCode (f : Fork) (addr : Nat) (o : Outcome) (st : State) : Outcome × State := Id.run do
  if o.status != .success then return (o,st)
  if (f.atLeast .spuriousDragon && o.output.size > 24576) ||
      (f.atLeast .london && Bytes.getZ o.output 0 == 0xef) then return (emptyOutcome .failure 0,st)
  let cost := 200 * o.output.size
  if cost > o.gasLeft then
    return (if f.atLeast .homestead then emptyOutcome .failure 0 else emptyOutcome .success o.gasLeft, st)
  let acc := (st.account? addr).getD {}
  return ({o with gasLeft := o.gasLeft-cost},st.setAccount addr (some {acc with code := o.output}))

def resumeCreate (parent : Frame) (addr : Nat) (o : Outcome) : Frame :=
  {parent with
    gas := parent.gas+o.gasLeft,
    stack := parent.stack.push (U256.ofNat (if o.status == .success then addr else 0)),
    returnData := if o.status == .revert then o.output else ByteArray.empty}

def stepSelfdestruct (ctx : Ctx) (fr : Frame) (st : State) : Step := Id.run do
  if fr.sp < 1 then return failWith st "stack underflow"
  if fr.isStatic then return failWith st "write protection"
  let ben := fr.arg 0 % addressMask
  let bal := st.balance fr.address
  let acc := st.account? ben
  let f := ctx.fork
  let cost := Gas.selfdestructGas f (!st.isWarmAddr f ben) (bal != 0) acc.isSome (acc.getD {}).isEmpty
  if fr.gas < cost then return failWith st "out of gas"
  let mut s := if Gas.hasAccessLists f then st.warmAddr ben else st
  if Gas.selfdestructRefund f != 0 && !(s.row fr.address).destruct then
    s := s.setRefund (s.refund + (Gas.selfdestructRefund f : Int))
  s := openCall f s fr.address ben bal
  if !f.atLeast .cancun || (s.row fr.address).created then
    s := (s.setBalance fr.address 0).addDestruct fr.address
  return .halt (emptyOutcome .success (fr.gas-cost)) s
end GuillotineSpec.Evm
