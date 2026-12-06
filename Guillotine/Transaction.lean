import GuillotineSpec.Core
import GuillotineSpec.Rlp
import Guillotine.Precompile

namespace Guillotine.Transaction

open GuillotineSpec Evm

structure Authorization where
  chainId : Nat
  address : Nat
  nonce : Nat
  parity : Nat
  r : Nat
  s : Nat

structure Tx where
  kind : Nat
  sender : Nat
  to : Option Nat
  chainId : Option Nat
  nonce : Nat
  value : Nat
  gasLimit : Nat
  data : Bytes
  maxFee : Nat
  priorityFee : Nat
  maxBlobFee : Nat
  blobHashes : Array Nat
  accessList : Array (Nat × Array Nat)
  authorizations : Array Authorization
  signedBytes : Bytes

private def halfOrder : Nat :=
  0x7fffffffffffffffffffffffffffffff5d576e7357a4501ddfe92f46681b20a0

private def recover (hash v r s : Nat) : Option Nat := do
  guard (v ≤ 1)
  let input := Bytes.ofNatBE hash 32 ++ Bytes.ofNatBE (27 + v) 32 ++
    Bytes.ofNatBE r 32 ++ Bytes.ofNatBE s 32
  let (true, _, out) ← Precompile.run .frontier 1 3000 input | none
  guard (out.size == 32)
  return Bytes.toNat out

private def num (n : Nat) : Rlp.Item := .str (Bytes.ofNatMinimal n)

private def addressItem (a : Nat) : Rlp.Item := .str (Bytes.ofNatBE a 20)

private def signatureNumber : Rlp.Item → Option Nat
  | .list _ => none
  | .str b => do
    guard (b.size ≤ 32 && (b.isEmpty || b[0]! != 0))
    return Bytes.toNat b

private def unsignedFields (tx : Tx) (chain : Nat) : List Rlp.Item := Id.run do
  let callFields := [num tx.gasLimit, (tx.to.map addressItem).getD (.str .empty),
    num tx.value, .str tx.data]
  if tx.kind == 0 then return [num tx.nonce, num tx.maxFee] ++ callFields
  let fees := if tx.kind == 1 then [num tx.maxFee] else [num tx.priorityFee, num tx.maxFee]
  let access := tx.accessList.toList.map fun (a, keys) =>
    Rlp.Item.list [addressItem a, .list (keys.toList.map fun k => .str (Bytes.ofNatBE k 32))]
  let fields := [num chain, num tx.nonce] ++ fees ++ callFields ++ [.list access]
  if tx.kind == 3 then
    return fields ++ [num tx.maxBlobFee, .list (tx.blobHashes.toList.map fun h => .str (Bytes.ofNatBE h 32))]
  if tx.kind == 4 then
    let auth := tx.authorizations.toList.map fun a =>
      Rlp.Item.list [num a.chainId, addressItem a.address, num a.nonce, num a.parity, num a.r, num a.s]
    return fields ++ [.list auth]
  return fields

private def check (b : Bool) (failure : String) : Except String Unit :=
  if b then .ok () else .error ("TransactionException." ++ failure)

-- Fixed-width fields must fit before encoding. Every execution-relevant value
-- must be covered by this envelope type's signature.
private def validFields (tx : Tx) : Bool :=
  let word (x : Nat) := decide (x < Word256.size)
  let address (x : Nat) := decide (x < 2^160)
  (tx.kind ≥ 2 || tx.priorityFee == tx.maxFee) &&
  (tx.kind != 0 || tx.accessList.isEmpty) &&
  (tx.kind == 3 || (tx.blobHashes.isEmpty && tx.maxBlobFee == 0)) &&
  (tx.kind == 4 || tx.authorizations.isEmpty) &&
  tx.to.all address && word tx.nonce && word tx.gasLimit && word tx.value &&
  word tx.maxFee && word tx.priorityFee && word tx.maxBlobFee && tx.blobHashes.all word &&
  tx.accessList.all (fun (a, keys) => address a && keys.all word) &&
  tx.authorizations.all (fun a => address a.address && word a.chainId && a.nonce ≤ Gas.u64Max &&
    a.parity ≤ 255 && word a.r && word a.s)

private def signatureParts (items : List Rlp.Item) : Option (Nat × Nat × Nat × List Rlp.Item) := do
  let si :: ri :: vi :: _ := items.reverse | none
  return (← signatureNumber vi, ← signatureNumber ri, ← signatureNumber si, [vi, ri, si])

def authenticate (f : Fork) (chain : Nat) (tx : Tx) : Except String Unit := do
  match tx.kind with
  | 0 => pure ()
  | 1 => check (f.atLeast .berlin) "TYPE_1_TX_PRE_FORK"
  | 2 => check (f.atLeast .london) "TYPE_2_TX_PRE_FORK"
  | 3 => check (f.atLeast .cancun) "TYPE_3_TX_PRE_FORK"
  | 4 => check (f.atLeast .prague) "TYPE_4_TX_PRE_FORK"
  | _ => throw "TransactionException.TYPE_NOT_SUPPORTED"
  check (validFields tx) "RLP_INVALID_HEADER"
  let invalid := "TransactionException.INVALID_SIGNATURE_VRS"
  let typed := tx.kind != 0
  let raw := tx.signedBytes
  if typed && raw[0]? != some tx.kind.toUInt8 then throw invalid
  let body := if typed then raw.extract 1 raw.size else raw
  let .ok (.list items, _) := Rlp.decode body | throw invalid
  let some (v, r, s, signature) := signatureParts items | throw invalid
  if f.atLeast .homestead && s > halfOrder then throw invalid
  let fields := unsignedFields tx chain
  let mut signFields := fields
  let mut parity := v
  if typed then
    check (tx.chainId.all (· == chain)) "INVALID_CHAINID"
    let some id := items.head?.bind signatureNumber | throw invalid
    check (id == chain) "INVALID_CHAINID"
  else if v == 27 || v == 28 then parity := v - 27
  else if f.atLeast .spuriousDragon && v ≥ 35 then
    check ((v - 35) / 2 == chain && tx.chainId.all (· == chain)) "INVALID_CHAINID"
    parity := (v - 35) % 2
    signFields := fields ++ [num chain, num 0, num 0]
  else throw invalid
  check (Rlp.encode (.list (fields ++ signature)) == body) "INVALID_SIGNATURE_VRS"
  let payload := Rlp.encode (.list signFields)
  let digest := Keccak.hashWord (if typed then (ByteArray.empty.push tx.kind.toUInt8) ++ payload else payload)
  check (recover digest parity r s == some tx.sender) "INVALID_SIGNATURE_VRS"

private def delegated (code : Bytes) : Bool :=
  code.size == 23 && code[0]! == 0xef && code[1]! == 1 && code[2]! == 0

private def authorize (chain : Nat) (st : State) (a : Authorization) : State := Id.run do
  if (a.chainId != 0 && a.chainId != chain) || a.nonce ≥ Gas.u64Max || a.parity > 1 || a.s > halfOrder then
    return st
  let payload := Rlp.encode (.list [num a.chainId, addressItem a.address, num a.nonce])
  let some authority := recover (Keccak.hashWord ((ByteArray.empty.push 5) ++ payload)) a.parity a.r a.s
    | return st
  let st := st.warmAddr authority
  let existing := st.account? authority
  let acc := existing.getD {}
  if acc.nonce != a.nonce || (!acc.code.isEmpty && !delegated acc.code) then return st
  let code := if a.address == 0 then ByteArray.empty
    else ByteArray.mk #[0xef, 1, 0] ++ Bytes.ofNatBE a.address 20
  let st := if existing.isSome then st.setRefund (st.refund + 12500) else st
  return st.setAccount authority (some { acc with nonce := acc.nonce + 1, code })

structure Result where
  state : State
  gasUsed : Nat
  success : Bool

/-- Raw message entry. Transaction validation, fee accounting and receipts surround
    the same execution entry used by the interpreter and its instrumented runs. -/
abbrev Invoke := Ctx → State → Nat → Option Nat → Nat → Nat → Nat → Bytes → Outcome × State

/-- A receipt retains its logs and refund for inspection. Only persistent accounts
    and nonzero storage cross the boundary into the following transaction. Fresh
    fixture allocations already contain the correct original slot values. -/
def beginState (previous : State) : State :=
  if previous.journal.isEmpty then previous
  else State.ofLists previous.accounts previous.storage

def apply (invoke : Invoke) (maxBlobs : Nat) (ctx : Ctx) (pre : State) (tx : Tx) : Except String Result := do
  let pre := beginState pre
  let f := ctx.fork
  authenticate f ctx.chainId tx
  let sender := (pre.account? tx.sender).getD {}
  let create := tx.to.isNone
  if tx.kind == 4 then
    check (!create) "TYPE_4_TX_CONTRACT_CREATION"
    check (!tx.authorizations.isEmpty) "TYPE_4_EMPTY_AUTHORIZATION_LIST"
  if tx.kind == 3 then check (!create) "TYPE_3_TX_CONTRACT_CREATION"
  check (!(f.atLeast .osaka) || tx.gasLimit ≤ 2^24) "GAS_LIMIT_EXCEEDS_MAXIMUM"
  check (tx.gasLimit ≤ ctx.gasLimit) "GAS_ALLOWANCE_EXCEEDED"
  check (!(f.atLeast .london) || sender.code.isEmpty || (f.atLeast .prague && delegated sender.code)) "SENDER_NOT_EOA"
  check (tx.nonce ≤ sender.nonce) "NONCE_MISMATCH_TOO_HIGH"
  check (sender.nonce ≤ tx.nonce) "NONCE_MISMATCH_TOO_LOW"
  check (tx.nonce < Gas.u64Max) "NONCE_IS_MAX"
  check (!create || !(f.atLeast .shanghai) || tx.data.size ≤ 49152) "INITCODE_SIZE_EXCEEDED"
  check (tx.priorityFee ≤ tx.maxFee) "PRIORITY_GREATER_THAN_MAX_FEE_PER_GAS"
  let baseFee := if f.atLeast .london then ctx.baseFee else 0
  check (baseFee ≤ tx.maxFee) "INSUFFICIENT_MAX_FEE_PER_GAS"
  if tx.kind == 3 then
    check (!tx.blobHashes.isEmpty) "TYPE_3_TX_ZERO_BLOBS"
    check (tx.blobHashes.size ≤ maxBlobs) "TYPE_3_TX_MAX_BLOB_GAS_ALLOWANCE_EXCEEDED"
    check (!f.atLeast .osaka || tx.blobHashes.size ≤ 6) "TYPE_3_TX_BLOB_COUNT_EXCEEDED"
    check (ctx.blobBaseFee ≤ tx.maxBlobFee) "INSUFFICIENT_MAX_FEE_PER_BLOB_GAS"
    check (tx.blobHashes.all (fun h => (h >>> 248) == 1)) "TYPE_3_TX_INVALID_BLOB_VERSIONED_HASH"
  let accessCost := tx.accessList.foldl (init := 0) fun total (_, keys) => total + 2400 + 1900 * keys.size
  let intrinsic := Gas.intrinsicGas f tx.data create + accessCost + 25000 * tx.authorizations.size
  let floor := Gas.calldataFloorGas f (Gas.calldataTokens f tx.data)
  check (intrinsic ≤ tx.gasLimit) "INTRINSIC_GAS_TOO_LOW"
  check (floor ≤ tx.gasLimit) "INTRINSIC_GAS_BELOW_FLOOR_GAS_COST"
  let blobGas := Gas.gasPerBlob * tx.blobHashes.size
  check (tx.value + tx.maxFee * tx.gasLimit + tx.maxBlobFee * blobGas ≤ sender.balance) "INSUFFICIENT_ACCOUNT_FUNDS"
  let price := min tx.maxFee (baseFee + tx.priorityFee)
  let debit := price * tx.gasLimit + ctx.blobBaseFee * blobGas
  let mut st := pre.setAccount tx.sender (some { sender with
    nonce := sender.nonce + 1, balance := sender.balance - debit })
  if f.atLeast .berlin then
    st := st.warmAddr tx.sender
    if let some to := tx.to then st := st.warmAddr to
    for (addr, keys) in tx.accessList do
      st := st.warmAddr addr
      for key in keys do st := st.warmSlot addr key
  if f.atLeast .shanghai then st := st.warmAddr ctx.coinbase
  for auth in tx.authorizations do st := authorize ctx.chainId st auth
  if f.atLeast .prague then
    if let some to := tx.to then
      let code := st.code to
      if delegated code then st := st.warmAddr (Bytes.toNat (code.extract 3 23))
  let ctx := { ctx with origin := tx.sender, gasPrice := price, baseFee, blobHashes := tx.blobHashes }
  let (outcome, after) := invoke ctx st tx.sender tx.to tx.nonce tx.value (tx.gasLimit - intrinsic) tx.data
  let used := max floor (tx.gasLimit - Gas.applyRefund f tx.gasLimit outcome.gasLeft after.refund.toNat)
  let paid := after.setBalance tx.sender (after.balance tx.sender + (tx.gasLimit - used) * price)
  let paid := paid.setBalance ctx.coinbase (paid.balance ctx.coinbase + used * (price - baseFee))
  return ⟨finalizeTxState f paid, used, outcome.status == .success⟩

end Guillotine.Transaction
