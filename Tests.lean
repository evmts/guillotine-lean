import Guillotine
import Guillotine.U256Tests
import Guillotine.TrieTests
import Guillotine.StateTests
import Guillotine.TransactionTests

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

private def unitTests : IO Unit := do
  U256Tests.run
  TrieTests.run
  StateTests.run
  TransactionTests.run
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
  for bytes in ["60038091015f5260205ff3", "600360048091025f5260205ff3",
                "60805f535f5160c01d5f5260205ff3", "60805f535f5160ff1d5f5260205ff3",
                "60208001515f5260205ff3",
                -- PUSH+binary operations, comparison guards and static jumps
                "6007600a03600302600504610100065f5260205ff3",
                "600160021b60ff1c60011d6003106004116005145f5260205ff3",
                "60056003811015600e57005b5f5260205ff3",
                "5f15600657005b602a5f5260205ff3",
                "6001600957005b5f80fd5b60075f5260205ff3",
                -- DUP DUP comparison, POP POP, SWAP1 POP, address mask
                "600360058081105f52818111602052505060405ff3",
                "600160029050805f5260205ff3",
                "5f1973ffffffffffffffffffffffffffffffffffffffff165f5260205ff3",
                -- PUSH MSTORE and PUSH MLOAD on fresh and existing memory
                "602a60405260405160605260806040f3",
                -- a counted loop whose head is compiled on its third arrival
                "5f5b6001018060081060025760005260206000f3",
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

/-- The two flags are the child processes started by `StateTests.run`. -/
def main (args : List String) : IO Unit := do
  match args with
  | [] => unitTests
  | ["--state-linear"] => StateTests.linear
  | ["--state-shared"] => StateTests.shared
  | _ => throw (IO.userError "usage: guillotine-lean-test")
