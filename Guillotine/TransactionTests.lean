import Guillotine.Transaction
import GuillotineSpec.Evm

namespace Guillotine.TransactionTests

open GuillotineSpec Evm

private def eip155 : Transaction.Tx :=
  { kind := 0, sender := 0x9d8a62f656a8d1615c1294fd71e9cfb3e4855a4f,
    to := some 0x3535353535353535353535353535353535353535, chainId := some 1,
    nonce := 9, value := 10^18, maxFee := 20 * 10^9, priorityFee := 20 * 10^9,
    gasLimit := 21000, data := .empty, maxBlobFee := 0, blobHashes := #[],
    accessList := #[], authorizations := #[], signedBytes := (Hex.parseBytes
      ("f86c098504a817c800825208943535353535353535353535353535353535353535" ++
       "880de0b6b3a76400008025a028ef61340bd939bc2195fe537567866003e1a15d" ++
       "3c71ff63e1590620aa636276a067cbe9d8997f761aecb703304b3800ccf555" ++
       "c9f3dc64214b297fb1966a3b6d83")).get! }

private def accessKeyLists : IO Unit := do
  for (n, header) in [(0,"c0"), (1,"e1"), (128,"f91080"), (4096,"fa021000")] do
    let keys := (List.range n).map fun k => Bytes.ofNatBE k 32
    let items := keys.map Rlp.Item.str
    let mut expected := ByteArray.emptyWithCapacity (33*n)
    for k in keys do
      expected := expected.push 0xa0
      expected := k.copySlice 0 expected expected.size 32 false
    unless Rlp.encodeItems items == expected &&
        Rlp.encode (.list items) == (Hex.parseBytes header).get! ++ expected do
      throw (IO.userError s!"RLP access list with {n} keys")

def run : IO Unit := do
  accessKeyLists
  let verify := Transaction.authenticate Fork.spuriousDragon 1
  let tx := eip155
  unless (verify tx).isOk && !(Transaction.authenticate .homestead 1 tx).isOk &&
      !(Transaction.authenticate .spuriousDragon 2 {tx with chainId := none}).isOk &&
      !(verify {tx with priorityFee := 0}).isOk && !(verify {tx with accessList := #[(1,#[])]}).isOk &&
      !(verify {tx with to := tx.to.map (· + 2^160)}).isOk &&
      !(verify {tx with signedBytes := tx.signedBytes.push 0}).isOk do
    throw (IO.userError "signed transaction authentication regression")
  let ctx : Ctx := {
    fork := .spuriousDragon, origin := 0, gasPrice := 0, coinbase := 0x42, timestamp := 0,
    number := 1, difficulty := 1, prevRandao := 0, gasLimit := 30_000_000, chainId := 1,
    baseFee := 1, blobBaseFee := 0 }
  let funded := State.ofLists [(tx.sender, {balance := 2 * tx.value, nonce := 9})] []
  let .ok receipt := Transaction.apply invokeTx 0 ctx funded tx
    | throw (IO.userError "EIP-155 transfer rejected")
  unless receipt.success && receipt.gasUsed == 21000 && receipt.state.balance tx.to.get! == tx.value &&
      receipt.state.balance ctx.coinbase == 21000 * tx.maxFee do
    throw (IO.userError "EIP-155 transfer receipt or pre-London fee settlement differs")
  let .error "TransactionException.NONCE_MISMATCH_TOO_LOW" := Transaction.apply invokeTx 0 ctx receipt.state tx
    | throw (IO.userError "accepted transaction replay")
  let address := 0x1000
  let initial := State.ofLists [(address, {balance := 21})] [((address, 7), 5)]
  let state := (((initial.sstore address 7 8).tstore address 7 9).warmSlot address 7).warmAddr address
  let state := ((state.setRefund 4800).markCreated address).addLog {address, topics := [1], data := .empty}
  let next := Transaction.beginState state
  unless next.balance address == 21 && next.sload address 7 == 8 && (next.slot address 7).original == 8 &&
      next.tload address 7 == 0 && !next.isWarmAddr .berlin address && !next.isWarmSlot address 7 &&
      next.logs.isEmpty && next.refund == 0 && !(next.row address).created && next.checkpoint == 0 do
    throw (IO.userError "transaction boundary did not reset execution-local state")

end Guillotine.TransactionTests
