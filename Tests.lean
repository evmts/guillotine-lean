import Guillotine
import Guillotine.U256Tests
import Guillotine.TrieTests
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

def main : IO Unit := do
  U256Tests.run
  TrieTests.run
  TransactionTests.run
  for tier in [Tier.tier0,.tier1,.adaptive] do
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
                "60208001515f5260205ff3"] do
    for gas in [:70] do
      let (raw,_) := execute bytes gas .tier0
      let (opt,_) := execute bytes gas .tier1
      expect "tier agreement at gas boundaries" (raw.status == opt.status && raw.gasLeft == opt.gasLeft &&
        raw.output == opt.output)
  let overflow := String.join (List.replicate 1024 "5f") ++ "60010100"
  for tier in [Tier.tier0,.tier1] do
    expect "fusion rejects intermediate stack overflow" ((execute overflow 10000 tier).1.status == .failure)
  let s := State.ofLists [(1,{balance := 50})] [((1,1),99)]
  let before := s.checkpoint
  let s := (((s.warmSlot 1 1).sstore 1 1 0).tstore 1 1 3).setBalance 1 10
  let s := s.rollback before
  expect "undo current, transient, warm and balance" (s.sload 1 1 == 99 && s.tload 1 1 == 0 &&
    !s.isWarmSlot 1 1 && s.balance 1 == 50)
  IO.println "Interpreter, arithmetic, journal and trie tests passed"
