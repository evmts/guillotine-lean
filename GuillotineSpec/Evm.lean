import GuillotineSpec.Messaging
import Guillotine.Hot

open Guillotine

namespace GuillotineSpec
namespace Evm

/-- A taken jump in the reference handlers shares the batched loop's bookkeeping. -/
@[inline] def jumpTo (ctx : Ctx) (fr : Frame) (st : State) (cost dest : Nat) (rest : Stack) : Step :=
  let r := arrive (fr.flags ctx.flags) fr.code fr.tags dest
  if !r.ok then failWith st "invalid jump"
  else
    let hot := fr.analyzed || (ctx.tier == .adaptive && r.tags.get! dest &&& 0x40 != 0)
    .next { fr with gas := fr.gas - cost, stack := rest, pc := dest, tags := r.tags, hot } st

/-- Instructions other than the pure word operations. -/
def stepOther (ctx : Ctx) (fr : Frame) (st : State) (op : Nat) : Step :=
  let f := ctx.fork
  let self := fr.address
  if op = 0x00 then .halt { status := .success, gasLeft := fr.gas, output := ByteArray.empty } st
  else if op = 0x20 then
    if fr.sp < 2 then failWith st "stack underflow"
    else
      let off := fr.arg 0
      let len := fr.arg 1
      let rest := fr.drop 2
      let cost := Gas.keccakGas len + rangeCost fr.memory off len
      if fr.gas < cost then failWith st "out of gas"
      else
        let mem := memExtend fr.memory (rangeEnd off len)
        pushResult { fr with memory := mem } st cost 2 rest (Keccak.hashWord (memRead mem off len))
  else if op = 0x30 then pushConst fr st 2 self
  else if op = 0x31 then
    if fr.sp < 1 then failWith st "stack underflow"
    else
      let w := fr.arg 0
      let rest := fr.drop 1
      let a := w % addressMask
      let cold := Gas.hasAccessLists f && !st.isWarmAddr f a
      let st1 := if Gas.hasAccessLists f then st.warmAddr a else st
      pushResult fr st1 (Gas.accountAccessCost f .balance cold) 1 rest (st1.balance a)
  else if op = 0x32 then pushConst fr st 2 ctx.origin
  else if op = 0x33 then pushConst fr st 2 fr.caller
  else if op = 0x34 then pushConst fr st 2 fr.value
  else if op = 0x35 then
    if fr.sp < 1 then failWith st "stack underflow"
    else
      let word := Memory.loadCalldata fr.calldata (fr.word 0)
      pushWord fr st 3 (fr.drop 1) word
  else if op = 0x36 then pushConst fr st 2 fr.calldata.size
  else if op = 0x37 ∨ op = 0x39 then
    if fr.sp < 3 then failWith st "stack underflow"
    else
      let dst := fr.arg 0
      let off := fr.arg 1
      let len := fr.arg 2
      let rest := fr.drop 3
      let cost := 3 + Gas.copyGas len + rangeCost fr.memory dst len
      if fr.gas < cost then failWith st "out of gas"
      else
        let src := if op = 0x37 then fr.calldata else fr.code
        let mem := memWrite (memExtend fr.memory (rangeEnd dst len)) dst (Bytes.sliceZ src off len)
        .next { fr with gas := fr.gas - cost, memory := mem, stack := rest, pc := fr.pc + 1 } st
  else if op = 0x38 then pushConst fr st 2 fr.code.size
  else if op = 0x3a then pushConst fr st 2 ctx.gasPrice
  else if op = 0x3b then
    if fr.sp < 1 then failWith st "stack underflow"
    else
      let w := fr.arg 0
      let rest := fr.drop 1
      let a := w % addressMask
      let cold := Gas.hasAccessLists f && !st.isWarmAddr f a
      let st1 := if Gas.hasAccessLists f then st.warmAddr a else st
      pushResult fr st1 (Gas.accountAccessCost f .extcodesize cold) 1 rest (st1.code a).size
  else if op = 0x3c then
    if fr.sp < 4 then failWith st "stack underflow"
    else
      let w := fr.arg 0
      let dst := fr.arg 1
      let off := fr.arg 2
      let len := fr.arg 3
      let rest := fr.drop 4
      let a := w % addressMask
      let cold := Gas.hasAccessLists f && !st.isWarmAddr f a
      let st1 := if Gas.hasAccessLists f then st.warmAddr a else st
      let cost := Gas.accountAccessCost f .extcodecopy cold + Gas.copyGas len + rangeCost fr.memory dst len
      if fr.gas < cost then failWith st "out of gas"
      else
        let mem := memWrite (memExtend fr.memory (rangeEnd dst len)) dst (Bytes.sliceZ (st1.code a) off len)
        .next { fr with gas := fr.gas - cost, memory := mem, stack := rest, pc := fr.pc + 1 } st1
  else if op = 0x3d then pushConst fr st 2 fr.returnData.size
  else if op = 0x3e then
    if fr.sp < 3 then failWith st "stack underflow"
    else
      let dst := fr.arg 0
      let off := fr.arg 1
      let len := fr.arg 2
      let rest := fr.drop 3
      if off + len > fr.returnData.size then failWith st "return data out of bounds"
      else
        let cost := 3 + Gas.copyGas len + rangeCost fr.memory dst len
        if fr.gas < cost then failWith st "out of gas"
        else
          let mem := memWrite (memExtend fr.memory (rangeEnd dst len)) dst (Bytes.sliceZ fr.returnData off len)
          .next { fr with gas := fr.gas - cost, memory := mem, stack := rest, pc := fr.pc + 1 } st
  else if op = 0x3f then
    if fr.sp < 1 then failWith st "stack underflow"
    else
      let w := fr.arg 0
      let rest := fr.drop 1
      let a := w % addressMask
      let cold := Gas.hasAccessLists f && !st.isWarmAddr f a
      let st1 := if Gas.hasAccessLists f then st.warmAddr a else st
      let h := match st1.account? a with
        | some acc => if acc.isEmpty then 0 else Keccak.hashWord acc.code
        | none => 0
      pushResult fr st1 (Gas.accountAccessCost f .extcodehash cold) 1 rest h
  else if op = 0x40 then
    if fr.sp == 0 then failWith st "stack underflow"
    else
      let n := fr.arg 0
      pushResult fr st 20 1 (fr.drop 1) (if n < ctx.number && ctx.number <= n+256 then ctx.blockHash n else 0)
  else if op = 0x41 then pushConst fr st 2 ctx.coinbase
  else if op = 0x42 then pushConst fr st 2 ctx.timestamp
  else if op = 0x43 then pushConst fr st 2 ctx.number
  else if op = 0x44 then pushConst fr st 2 (if f.atLeast .merge then ctx.prevRandao else ctx.difficulty)
  else if op = 0x45 then pushConst fr st 2 ctx.gasLimit
  else if op = 0x46 then pushConst fr st 2 ctx.chainId
  else if op = 0x47 then pushConst fr st 5 (st.balance self)
  else if op = 0x48 then pushConst fr st 2 ctx.baseFee
  else if op = 0x49 then
    if fr.sp < 1 then failWith st "stack underflow"
    else
      let i := fr.arg 0
      let rest := fr.drop 1
      pushResult fr st 3 1 rest (ctx.blobHashes.getD i 0)
  else if op = 0x4a then pushConst fr st 2 ctx.blobBaseFee
  else if op = 0x50 then
    if fr.sp < 1 then failWith st "stack underflow"
    else
      let rest := fr.drop 1
      if fr.gas < 2 then failWith st "out of gas"
      else .next { fr with gas := fr.gas - 2, stack := rest, pc := fr.pc + 1 } st
  else if op = 0x51 then
    if fr.sp < 1 then failWith st "stack underflow"
    else
      let off := fr.arg 0
      let rest := fr.drop 1
      let cost := 3 + rangeCost fr.memory off 32
      if fr.gas < cost then failWith st "out of gas"
      else
        let mem := memExtend fr.memory (off + 32)
        pushWord { fr with memory := mem } st cost rest (Memory.loadWord mem off)
  else if op = 0x52 ∨ op = 0x53 then
    if fr.sp < 2 then failWith st "stack underflow"
    else
      let off := fr.arg 0
      let v := fr.word 1
      let rest := fr.drop 2
      let len := if op = 0x52 then 32 else 1
      let cost := 3 + rangeCost fr.memory off len
      if fr.gas < cost then failWith st "out of gas"
      else
        let mem := memExtend fr.memory (off + len)
        let mem := if op = 0x52 then Memory.storeWord mem off v else Memory.storeByte mem off v
        .next { fr with gas := fr.gas - cost, memory := mem, stack := rest, pc := fr.pc + 1 } st
  else if op = 0x54 then
    if fr.sp < 1 then failWith st "stack underflow"
    else
      let slot := fr.arg 0
      let rest := fr.drop 1
      let p := st.probeSlot self slot (Gas.hasAccessLists f)
      pushResult fr p.st (Gas.sloadCost f p.cold) 1 rest p.value
  else if op = 0x55 then
    if fr.sp < 2 then failWith st "stack underflow"
    else
      let slot := fr.arg 0
      let v := fr.arg 1
      let rest := fr.drop 2
      if fr.isStatic then failWith st "write protection"
      else if Gas.sstoreHasSentry f && fr.gas ≤ Gas.sstoreSentryGas then failWith st "out of gas"
      else
        -- A failed frame is rolled back by its caller, so the warmed state is
        -- returned on every path and the pre-access state is never retained.
        let p := st.probeSlot self slot (Gas.hasAccessLists f)
        let (cost, refundDelta) := Gas.sstoreCost f p.original p.value v p.cold
        if fr.gas < cost then failWith p.st "out of gas"
        else
          let st2 := p.st.storeAt p.present p.index self slot v
          let st3 := if refundDelta = 0 then st2 else st2.setRefund (st2.refund + refundDelta)
          .next { fr with gas := fr.gas - cost, stack := rest, pc := fr.pc + 1 } st3
  else if op = 0x56 then
    if fr.sp < 1 then failWith st "stack underflow"
    else
      let dest := fr.arg 0
      let rest := fr.drop 1
      if fr.gas < 8 then failWith st "out of gas"
      else jumpTo ctx fr st 8 dest rest
  else if op = 0x57 then
    if fr.sp < 2 then failWith st "stack underflow"
    else
      let dest := fr.arg 0
      let cond := fr.arg 1
      let rest := fr.drop 2
      if fr.gas < 10 then failWith st "out of gas"
      else if cond = 0 then .next { fr with gas := fr.gas - 10, stack := rest, pc := fr.pc + 1 } st
      else jumpTo ctx fr st 10 dest rest
  else if op = 0x58 then pushConst fr st 2 fr.pc
  else if op = 0x59 then pushConst fr st 2 fr.memory.size
  else if op = 0x5a then pushConst fr st 2 (fr.gas - 2)
  else if op = 0x5b then
    if fr.gas < 1 then failWith st "out of gas"
    else
      let hot := fr.hot || (ctx.tier == .adaptive && fr.tags.get! fr.pc &&& 0x40 != 0)
      .next { fr with gas := fr.gas - 1, pc := fr.pc + 1, hot } st
  else if op = 0x5c then
    if fr.sp < 1 then failWith st "stack underflow"
    else
      let slot := fr.arg 0
      let rest := fr.drop 1
      pushResult fr st 100 1 rest (st.tload self slot)
  else if op = 0x5d then
    if fr.sp < 2 then failWith st "stack underflow"
    else
      let slot := fr.arg 0
      let v := fr.arg 1
      let rest := fr.drop 2
      if fr.isStatic then failWith st "write protection"
      else if fr.gas < 100 then failWith st "out of gas"
      else .next { fr with gas := fr.gas - 100, stack := rest, pc := fr.pc + 1 } (st.tstore self slot v)
  else if op = 0x5e then
    if fr.sp < 3 then failWith st "stack underflow"
    else
      let dst := fr.arg 0
      let src := fr.arg 1
      let len := fr.arg 2
      let rest := fr.drop 3
      let cost := 3 + Gas.copyGas len + rangeCost fr.memory (max dst src) len
      if fr.gas < cost then failWith st "out of gas"
      else
        let mem0 := memExtend fr.memory (rangeEnd (max dst src) len)
        let mem := memWrite mem0 dst (memRead mem0 src len)
        .next { fr with gas := fr.gas - cost, memory := mem, stack := rest, pc := fr.pc + 1 } st
  else if op = 0x5f then pushConst fr st 2 0
  else if 0x60 ≤ op ∧ op ≤ 0x7f then
    if fr.gas < 3 then failWith st "out of gas"
    else if fr.sp ≥ stackLimit then failWith st "stack overflow"
    else
      .next { fr with gas := fr.gas - 3, stack := fr.stack.push (U256.ofNat (Bytecode.pushValue fr.code fr.pc)),
                      pc := fr.pc + 1 + Bytecode.pushSize op } st
  else if 0x80 ≤ op ∧ op ≤ 0x8f then
    if fr.sp <= op - 0x80 then failWith st "stack underflow"
    else if fr.sp >= stackLimit then failWith st "stack overflow"
    else if fr.gas < 3 then failWith st "out of gas"
    else .next {fr with gas := fr.gas-3, pc := fr.pc+1, stack := fr.stack.push (fr.word (op-0x80))} st
  else if 0x90 ≤ op ∧ op ≤ 0x9f then
    let n := op - 0x90 + 1
    if fr.sp <= n then failWith st "stack underflow"
    else if fr.gas < 3 then failWith st "out of gas"
    else
      let a := fr.sp - 1
      let b := a - n
      let top := fr.stack.get a
      let deep := fr.stack.get b
      .next { fr with gas := fr.gas - 3, stack := (fr.stack.set a deep).set b top, pc := fr.pc + 1 } st
  else if 0xa0 ≤ op ∧ op ≤ 0xa4 then
    let n := op - 0xa0
    if fr.sp < 2 then failWith st "stack underflow"
    else
      let off := fr.arg 0
      let len := fr.arg 1
      let rest := fr.drop 2
      if rest.size < n then failWith st "stack underflow"
      else if fr.isStatic then failWith st "write protection"
      else
        let cost := Gas.logGas n len + rangeCost fr.memory off len
        if fr.gas < cost then failWith st "out of gas"
        else
          let mem := memExtend fr.memory (rangeEnd off len)
          let entry : Log := { address := self, topics := (List.range n).map (fun i => fr.arg (i+2)), data := memRead mem off len }
          .next { fr with gas := fr.gas - cost, memory := mem, stack := fr.drop (2+n), pc := fr.pc + 1 }
            (st.addLog entry)
  else if op = 0xf0 ∨ op = 0xf5 then stepCreate ctx fr st (op == 0xf5)
  else if op = 0xf1 then stepCall ctx fr st .call
  else if op = 0xf2 then stepCall ctx fr st .callcode
  else if op = 0xf4 then stepCall ctx fr st .delegatecall
  else if op = 0xfa then stepCall ctx fr st .staticcall
  else if op = 0xf3 ∨ op = 0xfd then
    if fr.sp < 2 then failWith st "stack underflow"
    else
      let off := fr.arg 0
      let len := fr.arg 1
      let cost := rangeCost fr.memory off len
      if fr.gas < cost then failWith st "out of gas"
      else
        let out := memRead (memExtend fr.memory (rangeEnd off len)) off len
        .halt { status := if op = 0xf3 then .success else .revert, gasLeft := fr.gas - cost, output := out } st
  else if op = 0xff then stepSelfdestruct ctx fr st
  else failWith st "invalid opcode"


/-- Execute one opcode, including all fork and stack checks. -/
def step (ctx : Ctx) (fr : Frame) (st : State) : Step := Id.run do
  if fr.pc >= fr.code.size then return .halt (emptyOutcome .success fr.gas) st
  let op := Bytes.getZ fr.code fr.pc
  if !Bytecode.isDefined ctx.fork op then return failWith st "invalid opcode"
  if op > 0x1e || op == 0 then return stepOther ctx fr st op
  let (staticCost, argc, _) := Bytecode.staticInfo op
  if fr.sp < argc then return failWith st "stack underflow"
  let cost := if op == 0x0a then Gas.expGas ctx.fork (fr.arg 1) else staticCost
  if fr.gas < cost then return failWith st "out of gas"
  let value := match argc with
    | 1 => (U256.unary? op).map fun g => g (fr.word 0)
    | 2 => (U256.binary? op).map fun g => g (fr.word 0) (fr.word 1)
    | _ => (U256.ternary? op).map fun g => g (fr.word 0) (fr.word 1) (fr.word 2)
  let some v := value | return failWith st "invalid opcode"
  return pushWord fr st cost (fr.drop argc) v

/-- Forced Tier 1 compiles the whole code before the first instruction. -/
private def shouldCompile (ctx : Ctx) (fr : Frame) : Bool :=
  ctx.tier == .tier1 && !fr.analyzed && fr.pc < fr.code.size

private def compileWhole (ctx : Ctx) (fr : Frame) : Frame × Nat :=
  let (tags, blocks) := compileAll (ctx.fork.atLeast .constantinople) fr.code
  ({fr with tags, analyzed := true, hot := true}, blocks)

private def lookupTags (code : Bytes) (fork : Fork) : List ((Fork × Bytes) × ByteArray) → Option ByteArray
  | [] => none
  | ((f, c), tags) :: rest =>
    if f == fork && c.size == code.size && c == code then some tags else lookupTags code fork rest

private def primeFrame (ctx : Ctx) (fr : Frame) : Frame :=
  if ctx.tier != .adaptive || fr.analyzed then fr
  else match lookupTags fr.code ctx.fork ctx.schedules with
    | some tags => {fr with tags, analyzed := true, hot := true}
    | none => fr

private def settleChild (o : Outcome) (s : State) (cp : Nat) : State :=
  if o.status == .success then s else s.rollback cp

/-- The outer bound counts slow dispatch iterations. The inner budget also
    counts every dispatch consumed by a native hot-loop batch. Both start at
    the same value, and the inner budget decreases at least once per iteration. -/
private def runLoop (ctx : Ctx) (base : UInt64) : Nat → Nat → Frame → State → Outcome × State
  | 0, _, _, st | _, 0, _, st => (emptyOutcome .outOfFuel 0, st)
  | iterations+1, fuel+1, frame, st =>
    let fr := if shouldCompile ctx frame then (compileWhole ctx frame).1 else frame
    let (fr, spent) := if ctx.tier == .reference then (fr,0) else Hot.run (fr.flags base) (fuel+1) fr
    if spent > fuel then (emptyOutcome .outOfFuel 0, st) else
    let remaining := fuel-spent
    match step ctx fr st with
    | .next next s => runLoop ctx base iterations remaining next s
    | .halt o s => (o,s)
    | .call child cp parent off len s =>
      let (o,s) := runLoop ctx base iterations remaining (primeFrame ctx child) s
      if o.status == .outOfFuel then (o,s.rollbackNested cp) else
      runLoop ctx base iterations remaining (resume parent o off len) (if o.status == .success then s else s.rollbackNested cp)
    | .create child cp parent addr s =>
      let (o,s) := runLoop ctx base iterations remaining (primeFrame ctx child) s
      if o.status == .outOfFuel then (o,s.rollbackNested cp) else
      let (o,s) := depositCode ctx.fork addr o s
      runLoop ctx base iterations remaining (resumeCreate parent addr o) (if o.status == .success then s else s.rollbackNested cp)
termination_by structural iterations _ _ _ => iterations

def run (ctx : Ctx) (fuel : Nat) (fr : Frame) (st : State) :=
  runLoop ctx ctx.flags fuel fuel (primeFrame ctx fr) st

inductive Event where
  | step (fr : Frame) (st : State) (op cost : Nat)
  | dispatch (tier : Nat) (fusion : String) (ops : Nat)
  | compileStart | compileEnd (blocks : Nat) | jumpdestProof
  | precompile (addr : Nat)

private def observedStep (ctx : Ctx) (fr : Frame) (st : State) : Step × Option Nat :=
  let op := Bytes.getZ fr.code fr.pc
  let kind : Option CallKind := match op with
    | 0xf1 => some .call
    | 0xf2 => some .callcode
    | 0xf4 => some .delegatecall
    | 0xfa => some .staticcall
    | _ => none
  match kind with
  | some k => if Bytecode.isDefined ctx.fork op then stepCallWith Prod.mk ctx fr st k
              else (step ctx fr st, none)
  | none => (step ctx fr st, none)

private def observeStep [Monad m] (emit : Event → m Unit) (ctx : Ctx) (fr : Frame) (st : State)
    (result : Step) (charge : Option Nat := none) : m Unit := do
  if fr.pc >= fr.code.size then return ()
  let op := Bytes.getZ fr.code fr.pc
  let cost := match result with
    | .next next _ => fr.gas-next.gas
    | .halt o _ => if o.status == .failure then Bytecode.staticGas ctx.fork op else fr.gas-o.gasLeft
    | .call _ _ parent _ _ _ | .create _ _ parent _ _ => fr.gas-parent.gas
  emit (.step fr st op (charge.getD cost))
  if (op == 0x56 || op == 0x57) && fr.sp >= (if op == 0x56 then 1 else 2)
      && (op == 0x56 || fr.arg 1 != 0) && fr.gas >= (if op == 0x56 then 8 else 10) then
    -- Replays the pure bookkeeping of the taken jump to time and count it.
    let flags := fr.flags ctx.flags
    let r := arrive flags fr.code fr.tags (fr.arg 0)
    if r.proved then emit .jumpdestProof
    if r.blocks != 0 then
      emit .compileStart
      let again := compileFrom (flags &&& 1 != 0) false fr.code (fr.code.size + 1) fr.tags (fr.arg 0) true 0
      emit (.compileEnd again.2)
  if [0xf1,0xf2,0xf4,0xfa].contains op && fr.sp >= (if op <= 0xf2 then 7 else 6) then
    let addr := fr.arg 1 % addressMask
    if Gas.isPrecompile ctx.fork addr && fr.depth < callDepthLimit &&
        (op > 0xf2 || fr.arg 2 <= st.balance fr.address) then
      if let .next .. := result then emit (.precompile addr)

/-- The logical steps of a fused dispatch, when every one of them succeeds. -/
private def fusedSteps (ctx : Ctx) : Nat → Frame → State → Array (Frame × State × Step) → Option (Array (Frame × State × Step))
  | 0, _, _, acc => some acc
  | k+1, fr, st, acc =>
    match step ctx fr st with
    | .next next s => fusedSteps ctx k next s (acc.push (fr, st, .next next s))
    | _ => none

/-- Hot.jump! tests the tag *before* arrival. A first proof or a promotion
    affects the next jump only. Keep the logical JUMPDEST event in this dispatch. -/
private def replayDispatch [Monad m] (emit : Event → m Unit) (ctx : Ctx) (tier : Nat)
    (fusion : String) (prior : Array (Frame × State × Step)) (fr : Frame) (st : State)
    (result : Step) (charge : Option Nat) : m Step := do
  let op := Bytes.getZ fr.code fr.pc
  let taken := op == 0x56 || (op == 0x57 && fr.sp >= 2 && fr.arg 1 != 0)
  let dest := match result with
    | .next next s =>
      if taken && ctx.tier != .reference && fr.gas >>> 62 == 0 && fr.pc >>> 31 == 0 &&
          next.gas != 0 && Bytes.getZ fr.tags next.pc &&& 0xc0 == 0xc0 then
        some (next,s)
      else none
    | _ => none
  if fr.pc < fr.code.size then
    emit (.dispatch tier fusion (prior.size + 1 + (if dest.isSome then 1 else 0)))
  for (f,s,r) in prior do observeStep emit ctx f s r
  observeStep emit ctx fr st result charge
  if let some (next,s) := dest then
    let after := step ctx next s
    observeStep emit ctx next s after
    return after
  return result

def observedLoop [Monad m] (emit : Event → m Unit) (ctx : Ctx) :
    Nat → Frame → State → m (Outcome × State)
  | 0, _, st => pure (emptyOutcome .outOfFuel 0, st)
  | fuel+1, frame, st => do
    let mut fr := frame
    if shouldCompile ctx fr then
      emit .compileStart
      let (compiled, blocks) := compileWhole ctx fr
      fr := compiled
      emit (.compileEnd blocks)
    let tier := if fr.hot || fr.analyzed then 1 else 0
    let op := fr.code.get! fr.pc
    let tag := fr.tags.get! fr.pc
    if tag != 0 && op != 0x5b && ctx.tier != .tier0 && ctx.tier != .reference &&
        fr.gas >>> 62 == 0 && fr.pc >>> 31 == 0 then
      -- The batched loop leaves a fusion to the single-opcode handlers when a
      -- load or store would expand memory, so such runs count as plain dispatches.
      let steady (steps : Array (Frame × State × Step)) := steps.all fun (f, _, r) =>
        match r with | .next next _ => next.memory.size == f.memory.size | _ => false
      if let some steps := (fusedSteps ctx (fusionOps tag) fr st #[]).filter steady then
        if let some (last, s, r) := steps.back? then
          let result ← replayDispatch emit ctx tier (fusionName tag) steps.pop last s r none
          if let .next next s := result then return ← observedLoop emit ctx fuel next s
    let (result, charge) := observedStep ctx fr st
    let result ← replayDispatch emit ctx tier "" #[] fr st result charge
    match result with
    | .next next s => observedLoop emit ctx fuel next s
    | .halt o s => return (o,s)
    | .call child cp parent off len s =>
      let (o,s) ← observedLoop emit ctx fuel (primeFrame ctx child) s
      if o.status == .outOfFuel then return (o,s.rollbackNested cp)
      observedLoop emit ctx fuel (resume parent o off len) (if o.status == .success then s else s.rollbackNested cp)
    | .create child cp parent addr s =>
      let (o,s) ← observedLoop emit ctx fuel (primeFrame ctx child) s
      if o.status == .outOfFuel then return (o,s.rollbackNested cp)
      let (o,s) := depositCode ctx.fork addr o s
      observedLoop emit ctx fuel (resumeCreate parent addr o) (if o.status == .success then s else s.rollbackNested cp)

def runObserved [Monad m] (observe : Event → m Unit) (ctx : Ctx) (fuel : Nat) (fr : Frame) (st : State) :=
  observedLoop observe ctx fuel (primeFrame ctx fr) st

/-- Pass the journal position explicitly so the caller releases the old state before execution. -/
@[noinline] private def runTxCreation (ctx : Ctx) (s : State) (sender addr value gas : Nat)
    (data : Bytes) (cp : Nat) : Outcome × State := Id.run do
  let fr : Frame := { code := data, gas, address := addr, caller := sender, value,
                      calldata := ByteArray.empty, isStatic := false }
  let (o,s) := run ctx (gas+1040) fr (createAccount s ctx.fork sender addr value)
  let (o,s) := depositCode ctx.fork addr o s
  return (o,settleChild o s cp)

/-- Raw message or creation after upfront payment, sender nonce increment and
    authorization processing. Execution failure rolls back only call effects. -/
def invokeTx (ctx : Ctx) (pre : State) (sender : Nat) (to : Option Nat) (nonce value gas : Nat)
    (data : Bytes) : Outcome × State := Id.run do
  if let some target := to then
    -- Read the checkpoint before the first write. Reading it afterwards keeps
    -- `pre` alive, and that write then copies the whole prestate.
    let cp := pre.checkpoint
    let s := openCall ctx.fork pre sender target value
    if let some o := precompileOutcome ctx.fork target gas data then
      return (o,settleChild o s cp)
    let code := s.code target
    let (code,s) := match delegateTarget ctx.fork code with
      | some a => (delegatedCode ctx.fork s a,s.warmAddr a)
      | none => (code,s)
    let fr : Frame := { code, gas, address := target, caller := sender, value, calldata := data, isStatic := false }
    let (o,s) := run ctx (gas+1040) fr s
    return (o,settleChild o s cp)
  else
    let addr := createAddress sender nonce data none
    let s := if Gas.hasAccessLists ctx.fork then pre.warmAddr addr else pre
    if collision s addr then return (emptyOutcome .failure 0,s)
    let cp := s.checkpoint
    return runTxCreation ctx s sender addr value gas data cp

end Evm
end GuillotineSpec
