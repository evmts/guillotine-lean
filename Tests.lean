import Guillotine
import Guillotine.U256Tests
import Guillotine.TrieTests
import Guillotine.StateTests
import Guillotine.TransactionTests
import Guillotine.Trace

open Guillotine GuillotineSpec Evm

private def expect (name : String) (pass : Bool) : IO Unit :=
  unless pass do throw (IO.userError s!"failed {name}")

private def context (fork : Fork) (tier : Tier) : Ctx :=
  {fork, tier, origin := 0x200, gasPrice := 0, coinbase := 0x300, timestamp := 0,
   number := 10, difficulty := 0, prevRandao := 0, gasLimit := 10000000, chainId := 1,
   baseFee := 0, blobBaseFee := 1}

private def execute (code : String) (gas : Nat) (tier := Tier.adaptive)
    (fork := Fork.osaka) : Outcome × State :=
  let bytes := (Hex.parseBytes code).get!
  let st := State.ofLists [(0x1000, {code := bytes})] []
  invokeTx (context fork tier) st 0x200 (some 0x1000) 0 0 gas ByteArray.empty

private def testFrame (code : String) (gas : Nat) : Frame :=
  {code := (Hex.parseBytes code).get!, gas, address := 0x1000, caller := 0x200,
   value := 0, calldata := .empty, isStatic := false}

private def bounded (ctx : Ctx) (fr : Frame) (st : State) (fuel : Nat) (status : Status) :
    IO Trace.Counters := do
  let (plain,_) := Evm.run ctx fuel fr st
  let counts ← IO.mkRef ({} : Trace.Counters)
  let (seen,_) ← runObserved (Trace.count counts) ctx fuel fr st
  expect s!"bounded execution {repr ctx.tier} {fuel} {repr status}"
    (plain.status == status && seen.status == status && plain.gasLeft == seen.gasLeft && plain.output == seen.output)
  counts.get

private def fuelTests : IO Unit := do
  let child := (Hex.parseBytes "600100").get!
  let st := State.ofLists [(0x40, {code := child})] []
  let call (gas : Nat) := {testFrame "fa00" 100000 with
    stack := [0,0,0,0,0x40,gas].foldl (fun s n => Stack.push s (U256.ofNat n)) Stack.empty}
  let create := {testFrame "f000" 100000 with
    memory := child ++ Bytes.zeros 29
    stack := [3,0,0].foldl (fun s n => Stack.push s (U256.ofNat n)) Stack.empty}
  for tier in [Tier.reference,.tier0,.tier1,.adaptive] do
    let ctx := context .osaka tier
    for fr in [call 4096,create] do
      let c ← bounded ctx fr st 2 .outOfFuel
      expect "no parent STOP after fuel exhaustion" (c.ops[0]! == 0)
      discard <| bounded ctx fr st 3 .success
    let c ← bounded ctx (call 1) st 2 .success
    expect "child out of gas resumes parent" (c.ops[0]! == 1)

private def countedLoop := "5f5b6001018060041160015760005260206000f3"

private def dispatchTests : IO Unit := do
  let copy := {testFrame "5e00" 6 with
    memory := (Bytes.zeros 31).push 42
    stack := [1,31,0].foldl (fun s n => Stack.push s (U256.ofNat n)) Stack.empty}
  for fork in [Fork.cancun, .osaka] do
    let (after,spent) := Hot.run (context fork .tier0).flags 2 copy
    expect "steady MCOPY stays in the hot loop"
      (spent == 1 && after.pc == 1 && after.gas == 0 && after.memory[0]! == 42)
  let jump := testFrame "6003565b00" 12
  let cold := context .osaka .adaptive
  let warm := {cold with schedules := [((.osaka,jump.code), (compileAll true jump.code).1)]}
  let c ← bounded warm jump {} 2 .success
  expect "warm jump consumes destination" (c.total == 4 && c.dispatches == 2 && c.ops[0x5b]! == 1)
  let c ← bounded warm {jump with gas := 11} {} 2 .failure
  expect "unpaid destination dispatched separately" (c.total == 3 && c.dispatches == 2)
  let c ← bounded cold jump {} 4 .success
  expect "first cold arrival" (c.total == 4 && c.dispatches == 4 && c.proofs == 1)
  let loop := testFrame countedLoop 133
  let c ← bounded (context .osaka .tier0) loop {} 36 .success
  expect "two repeated tier 0 jumps" (c.total == 38 && c.dispatches == 36 && c.promotions == 0)
  let c ← bounded cold loop {} 35 .success
  expect "third taken arrival promotes" (c.total == 38 && c.dispatches == 35 &&
    c.promotions == 1 && c.blocks == 1 && c.fusions.getD "PUSH_JUMPI" 0 == 1)
  let c ← bounded cold (testFrame "5f5b6001018060051160015760005260206000f3" 162) {} 39 .success
  expect "jump after promotion consumes destination" (c.total == 46 && c.dispatches == 39 && c.promotions == 1)

/-- Compare every live word and the first hidden one after each mutation.
    Force a full slab, a shrink to zero and regrowth before random operations. -/
private def stackTrace (seed : UInt64) : IO Unit := do
  let next := fun (x : UInt64) => x * 6364136223846793005 + 1442695040888963407
  let mut state := seed
  let mut actual := Stack.empty
  let mut model : Array U256 := #[]
  for step in [:4096] do
    let a := next state
    let b := next a
    let c := next b
    let d := next c
    state := next d
    let word : U256 := ⟨a, b, c, d⟩
    let op := (state >>> 32).toNat % 8
    if step == 1024 || (step > 2048 && op == 0) then
      let n := if step == 1024 then 0 else state.toNat % (model.size + 2)
      actual := actual.shrink n
      model := model.extract 0 n
    else if model.size < 1024 && (step ≤ 2048 || op < 5) then
      actual := actual.push word
      model := model.push word
    else
      let i := state.toNat % (model.size + 1)
      actual := actual.set i word
      if i < model.size then model := model.set! i word
    unless actual.toArray == model && actual.get model.size == 0 do
      throw <| IO.userError s!"stack trace seed={seed} step={step} expected height={model.size}"

/-- A live snapshot forces the shared-slab path through each of the 1,024
    writes. Every replacement must preserve both neighbors and the snapshot. -/
private def stackSetTests : IO Unit := do
  let words := (Array.range 1024).map fun i =>
    let n := i.toUInt64
    U256.mk n (n + 1024) (n + 2048) (n + 3072)
  let snapshot := words.foldl Stack.push Stack.empty
  let replacement : U256 := ⟨0x7ff0000000000001, 0xfff8000000000000, 0x8000000000000000, 0xffffffffffffffff⟩
  for i in [:words.size] do
    let updated := snapshot.set i replacement
    unless updated.toArray == words.set! i replacement && snapshot.get i == words[i]! do
      throw <| IO.userError s!"shared stack write at {i}"
  for i in [1024, 1025, 2^64, 2^64 + 1] do
    expect s!"absent slot {i} cannot alias a live word" ((snapshot.set i replacement).toArray == words)
  expect "snapshot retained every limb" (snapshot.toArray == words)

/-- Drain every word to memory in bottom-to-top order after one stack opcode.
    PUSH2 offsets include the boundary at 256 bytes. -/
private def drainStack (height : Nat) : String := Id.run do
  let mut code := ""
  for i in [:height] do
    code := code ++ "61" ++ Hex.ofBytes (Bytes.ofNatBE (32 * (height - i - 1)) 2) ++ "52"
  return code ++ "61" ++ Hex.ofBytes (Bytes.ofNatBE (32 * height) 2) ++ "5ff3"

/-- Test each DUP and SWAP at its minimum depth, one word short and at capacity.
    Compare returned bytes with a list permutation independent of the interpreter. -/
private def stackOpcodeTests : IO Unit := do
  let word := fun (i : Nat) => Bytes.ofNatBE ((i+1) * (2^192 + 2^128 + 2^64 + 1)) 32
  let full := String.join (List.replicate 1024 "5f")
  for depth in [1:17] do
    for dup in [false, true] do
      let op := Hex.ofNat ((if dup then 0x7f else 0x8f) + depth)
      let middle := (List.range (depth - 1)).map fun i => word (i+1)
      let input := [word 0] ++ middle ++ (if dup then [] else [word depth])
      let output := if dup then input ++ [word 0] else [word depth] ++ middle ++ [word 0]
      let expected := output.foldl (· ++ ·) ByteArray.empty
      let push := fun (words : List ByteArray) => String.join (words.map fun w => "7f" ++ Hex.ofBytes w)
      let program := push input ++ op ++ drainStack output.length
      -- Each PUSH and stack instruction costs three. Each store costs three
      -- for its offset, three for MSTORE, and three for memory (at most 17 words).
      let gas := 3 * input.length + 3 + 9 * output.length + 5
      for tier in [Tier.reference, .tier0, .tier1, .adaptive] do
        let label := s!"stack opcode 0x{op} {repr tier}"
        let (ok, _) := execute program gas tier
        expect label (ok.status == .success && ok.gasLeft == 0 && ok.output == expected)
        let (short, _) := execute (push input.tail ++ op ++ "00") 10000 tier
        expect (label ++ " underflow") (short.status == .failure && short.gasLeft == 0)
        let (limit, _) := execute (full ++ op ++ "00") 10000 tier
        expect (label ++ " capacity") (if dup then limit.status == .failure && limit.gasLeft == 0
          else limit.status == .success && limit.gasLeft == 10000 - 2 * 1024 - 3)

private def unitTests : IO Unit := do
  U256Tests.run
  TrieTests.run
  StateTests.run
  TransactionTests.run
  fuelTests
  dispatchTests
  stackSetTests
  stackOpcodeTests
  let data := (Hex.parseBytes "010203040506070809").get!
  for i in [:8] do
    for off in [data.size - i - 1, data.size, Gas.u64Max - i] do
      expect s!"padded limb at {off}" (Memory.limbAtU data off.toUInt64 == Memory.limbAt data off)
  let repaired := [("600360048091015f5260205ff3", 7, "DUP1_SWAP2_ADD"),
                   ("602a60405260208001515f5260205ff3", 42, "DUP_ADD_MLOAD"),
                   ("60056003811015600b57005b5f5260205ff3", 5, "ISZERO_PUSH_JUMPI"),
                   ("6001600a57005b5f80fd5b60075f5260205ff3", 7, "PUSH_JUMPI"),
                   (countedLoop, 4, "PUSH_JUMPI")]
  for (bytes, value, fusion) in repaired do
    let c ← bounded (context .osaka .tier1) (testFrame bytes 133) {} 100 .success
    expect s!"reached {fusion}" (c.fusions.getD fusion 0 > 0)
    for tier in [Tier.reference,.tier0,.tier1,.adaptive] do
      let (o,_) := execute bytes 133 tier
      expect s!"successful result {bytes}" (o.status == .success && o.output == Bytes.ofNatBE value 32 &&
        (bytes != countedLoop || o.gasLeft == 0))
  for tier in [Tier.reference,.tier0,.tier1,.adaptive] do
    let (o,_) := execute "600360040160005260206000f3" 100 tier
    expect "add, memory, return" (o.status == .success && o.gasLeft == 76 && Bytes.toNat o.output == 7)
    let (o,_) := execute "6250605b600356" 100 tier
    expect "PUSH data is not JUMPDEST" (o.status == .failure && o.gasLeft == 0)
    let (o,_) := execute "6003565b00" 12 tier
    expect "jump exhausts gas exactly" (o.status == .success && o.gasLeft == 0)
    let (o,_) := execute "6003565b00" 11 tier
    expect "JUMPDEST consumes gas" (o.status == .failure && o.gasLeft == 0)
    let (_,s) := execute "60015f555f5ffd" 100000 tier
    expect "revert storage" (s.sload 0x1000 0 == 0)
    let (o,_) := execute "5f" 10 tier .london
    expect "fork-invalid PUSH0" (o.status == .failure)
    let (o,_) := execute "602a60005260206000f3" 18 tier
    expect "memory expansion exact gas" (o.status == .success && o.gasLeft == 0 && o.output.size == 32)
    let (o,_) := execute "600060006000f05f5260205ff3" 100000 tier
    expect "CREATE" (o.status == .success && Bytes.toNat o.output == createAddress 0x1000 0 ByteArray.empty none)
  -- Each fusion must match its logical opcodes, including every intermediate
  -- out-of-gas boundary, stack overflow during DUP/PUSH and memory expansion.
  for bytes in repaired.map (·.1) ++ ["600360048091025f5260205ff3",
                "60805f535f5160c01d5f5260205ff3", "60805f535f5160ff1d5f5260205ff3",
                -- PUSH+binary operations, comparison guards and static jumps
                "6007600a03600302600504610100065f5260205ff3",
                "600160021b60ff1c60011d6003106004116005145f5260205ff3",
                "5f15600657005b602a5f5260205ff3",
                -- DUP DUP comparison, POP POP, SWAP1 POP, address mask
                "600360058081105f52818111602052505060405ff3",
                "600160029050805f5260205ff3",
                "5f1973ffffffffffffffffffffffffffffffffffffffff165f5260205ff3",
                -- PUSH MSTORE and PUSH MLOAD on fresh and existing memory
                "602a60405260405160605260806040f3",
                -- memory, hashing and calldata copies with expansion
                "60ff5f5360205f2060205260406020205f5260205ff3",
                "60206000600037602060006020396040515f5260405ff3"] do
    for gas in [:140] do
      let (ref,_) := execute bytes gas .reference
      for tier in [Tier.tier0,.tier1,.adaptive] do
        let (opt,_) := execute bytes gas tier
        expect s!"tier agreement at gas boundaries {bytes} gas {gas}" (ref.status == opt.status &&
          ref.gasLeft == opt.gasLeft && ref.output == opt.output)
  -- Jump targets preceded by immediates that resemble PUSH opcodes need the
  -- anchored proof. Push data holding 0x5b must stay invalid at any distance.
  for (bytes, valid) in [("61017f6006565b00", true), ("7f00000000000000000000000000000000000000000000000000000000000000605b602656005b00", true),
                         ("605b600156", false), ("617f5b600256", false),
                         ("7f5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b601056", false)] do
    for tier in [Tier.reference,.tier0,.tier1,.adaptive] do
      let (o,_) := execute bytes 1000 tier
      expect s!"jump validity {bytes}" ((o.status == .success) == valid)
    let code := (Hex.parseBytes bytes).get!
    for dest in [:code.size + 2] do
      expect s!"lazy proof equals full analysis {bytes} {dest}"
        (lazyDest code dest == Bytecode.isValidJumpDest (Bytecode.jumpdests code) dest)
  for seed in [0x1227, 0x7ff8000000000001, 0xffffffffffffffff] do
    stackTrace seed
  -- Limbs that look like NaNs must survive the unboxed stack bit for bit.
  let odd : List U256 := [⟨0x7ff0000000000001, 0xfff8000000000000, 0xffffffffffffffff, 0x7ff8000000000001⟩,
    ⟨0xfff0000000000001, 0x7fffffffffffffff, 0x8000000000000000, 0xfff7ffffffffffff⟩]
  let stack := odd.foldl Stack.push Stack.empty
  expect "stack words are bit exact" (stack.toArray.toList == odd && stack.size == 2)
  let code := "7f7ff0000000000001fff8000000000000ffffffffffffffff7ff80000000000015f5260205ff3"
  for tier in [Tier.reference,.tier0,.tier1,.adaptive] do
    let (o,_) := execute code 1000 tier
    expect "NaN-shaped word through the loop" (o.status == .success &&
      Bytes.toNat o.output == 0x7ff0000000000001fff8000000000000ffffffffffffffff7ff8000000000001)
  let overflow := String.join (List.replicate 1024 "5f") ++ "60010100"
  for tier in [Tier.reference,.tier0,.tier1,.adaptive] do
    expect "fusion rejects intermediate stack overflow" ((execute overflow 10000 tier).1.status == .failure)
  let s := State.ofLists [(1,{balance := 50})] [((1,1),99)]
  let before := s.checkpoint
  let s := (((s.warmSlot 1 1).sstore 1 1 0).tstore 1 1 3).setBalance 1 10
  let s := s.rollback before
  expect "undo current, transient, warm and balance" (s.sload 1 1 == 99 && s.tload 1 1 == 0 &&
    !s.isWarmSlot 1 1 && s.balance 1 == 50)
  IO.println "Interpreter, arithmetic, journal and trie tests passed"

/-- State linearity controls and a fixed-width workload for the RLP scaling check. -/
def main (args : List String) : IO Unit := do
  match args with
  | [] => unitTests
  | ["--state-linear"] => StateTests.linear
  | ["--state-shared"] => StateTests.shared
  | ["--rlp-keys", count] =>
    let some n := count.toNat? | throw (IO.userError "invalid key count")
    let keys := List.replicate n (Rlp.Item.str (Bytes.zeros 32))
    IO.println (Rlp.encodeItems keys).size
  | _ => throw (IO.userError "usage: guillotine-lean-test")
