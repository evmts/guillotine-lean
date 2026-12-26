import Lean.Data.Json
import Guillotine.Transaction
import Guillotine.Trie

namespace Guillotine.Fixture

open Lean GuillotineSpec Evm
abbrev Parse := Except String

private def field := Json.getObjVal?
private def opt (j : Json) (key : String) := (field j key).toOption

private def numeric (j : Json) : Parse Nat := do
  if let .ok n := j.getNat? then return n
  let s ← j.getStr?
  if s.startsWith "0x" then
    let digits := (s.drop 2).toString
    if digits.isEmpty then throw "empty quantity"
    return ← (Hex.parseNat digits).elim (.error "invalid hexadecimal quantity") pure
  return ← s.toNat?.elim (.error "invalid decimal quantity") pure

private def number (j : Json) (k : String) := field j k >>= numeric

private def address (j : Json) : Parse Nat := do
  let n ← numeric j
  if n >= addressMask then throw "address exceeds 160 bits"
  return n

private def numOr (j : Json) (k : String) (d := 0) : Parse Nat :=
  match opt j k with
  | none => pure d
  | some v => numeric v

private def bytes (j : Json) : Parse Bytes := do
  let s ← j.getStr?
  if !s.startsWith "0x" then throw "expected 0x-prefixed byte string"
  let hex := (s.drop 2).toString
  if hex == "-" then throw "invalid byte string"
  return ← (Hex.parseBytes hex).elim (.error "invalid hexadecimal byte string") pure

private def array (j : Json) (k : String) := field j k >>= Json.getArr?
private def arrayOr (j : Json) (k : String) : Parse (Array Json) :=
  match opt j k with
  | some a => a.getArr?
  | none => pure #[]

private def atIndex (j : Json) (k : String) (i : Nat) : Parse Json := do
  let items ← array j k
  return ← items[i]?.elim (.error s!"{k} index {i} out of range") pure

private def parsePre (json : Json) : Parse State := do
  let mut accounts := []
  let mut slots := []
  for (addr, j) in (← json.getObj?).toList do
    let a ← address (.str addr)
    let account : Account := {
      balance := ← number j "balance", nonce := ← number j "nonce",
      code := ← field j "code" >>= bytes }
    accounts := (a, account) :: accounts
    for (slot, value) in (← (← field j "storage").getObj?).toList do
      let key ← numeric (.str slot)
      if key >= Word256.size then throw "storage key exceeds 256 bits"
      slots := ((a, key), ← numeric value) :: slots
  return State.ofLists accounts slots

private def context (fork : Fork) (tier : Tier) (name : String) (env config : Json) : Parse (Ctx × Nat) := do
  let excess ← numOr env "currentExcessBlobGas"
  let schedule := ((opt config "blobSchedule").bind (fun table => opt table name)).getD .null
  let (_, defaultMax, defaultFraction) := (Gas.blobSchedule fork).getD (0, 6, 3338477)
  let maxBlobs ← numOr schedule "max" defaultMax
  let fraction ← numOr schedule "baseFeeUpdateFraction" defaultFraction
  if fraction == 0 then throw "zero blob base fee fraction"
  let blobFee := match Gas.blobSchedule fork with
    | none => 0
    | some _ => (Gas.fakeExponential 1 excess fraction).getD Word256.maxU
  let baseFee ← if fork.atLeast .london then numOr env "currentBaseFee" else pure 0
  return ({
    tier, fork, origin := 0, gasPrice := 0, coinbase := ← field env "currentCoinbase" >>= address,
    timestamp := ← number env "currentTimestamp", number := ← number env "currentNumber",
    difficulty := ← numOr env "currentDifficulty", prevRandao := ← numOr env "currentRandom",
    gasLimit := ← number env "currentGasLimit", chainId := ← numOr config "chainid" 1,
    baseFee,
    blobBaseFee := blobFee,
    blockHash := fun n => Keccak.hashWord (toString n).toUTF8 }, maxBlobs)

private def access (j : Json) : Parse (Nat × Array Nat) := do
  return (← number j "address", ← (← array j "storageKeys").mapM numeric)

private def authorization (j : Json) : Parse Transaction.Authorization := do
  return {
    chainId := ← number j "chainId", address := ← number j "address", nonce := ← number j "nonce",
    parity := ← number j "v", r := ← number j "r", s := ← number j "s" }

private def parseTx (tx post : Json) : Parse Transaction.Tx := do
  let idx ← field post "indexes"
  let i ← number idx "data"
  let accessEntry ← match opt tx "accessLists" with
    | some _ => atIndex tx "accessLists" i
    | none => pure .null
  let kind := if (opt tx "authorizationList").isSome then 4 else if (opt tx "blobVersionedHashes").isSome then 3
    else if (opt tx "maxFeePerGas").isSome then 2 else if accessEntry != .null then 1 else 0
  let gasPrice ← if kind ≥ 2 then number tx "maxFeePerGas" else number tx "gasPrice"
  let to ← field tx "to"
  let to? ← if to == .null || to == .str "" || to == .str "0x" then pure none else some <$> numeric to
  let priorityFee ← if kind ≥ 2 then number tx "maxPriorityFeePerGas" else pure gasPrice
  let accessList ← if accessEntry == .null then pure #[] else accessEntry.getArr? >>= (·.mapM access)
  return {
    kind, sender := ← field tx "sender" >>= address, to := to?, chainId := ← (opt tx "chainId").mapM numeric,
    nonce := ← number tx "nonce", value := ← atIndex tx "value" (← number idx "value") >>= numeric,
    gasLimit := ← atIndex tx "gasLimit" (← number idx "gas") >>= numeric, data := ← atIndex tx "data" i >>= bytes,
    maxFee := gasPrice, priorityFee,
    maxBlobFee := ← numOr tx "maxFeePerBlobGas", blobHashes := ← (← arrayOr tx "blobVersionedHashes").mapM numeric,
    accessList,
    authorizations := ← (← arrayOr tx "authorizationList").mapM authorization,
    signedBytes := ← field post "txbytes" >>= bytes }

private def stateDifference (actual : State) (expectedJson : Json) : Parse String := do
  let expected ← parsePre expectedJson
  for (a, want) in expected.accounts do
    let some got := actual.account? a | return s!"missing account 0x{Hex.ofNat a}"
    let label := s!"account 0x{Hex.ofNat a}"
    if got.nonce != want.nonce then return s!"{label} nonce {got.nonce}, expected {want.nonce}"
    if got.code != want.code then return s!"{label} code hash 0x{Hex.ofBytes (Keccak.hash got.code)}, expected 0x{Hex.ofBytes (Keccak.hash want.code)}"
    if got.balance != want.balance then return s!"{label} balance {got.balance}, expected {want.balance}"
  for (a, _) in actual.accounts do
    if (expected.account? a).isNone then return s!"unexpected account 0x{Hex.ofNat a}"
  for ((a, key), _) in expected.storage ++ actual.storage do
    let got := actual.sload a key
    let want := expected.sload a key
    if got != want then return s!"slot 0x{Hex.ofNat a}[0x{Hex.ofNat key}] = {got}, expected {want}"
  return "account fields match the expected state"

private def checkPost (invoke : Transaction.Invoke) (maxBlobs : Nat) (ctx : Ctx) (pre : State) (tx post : Json) : Parse Unit := do
  let tx ← parseTx tx post
  let want ← (opt post "expectException").mapM Json.getStr?
  let result := Transaction.apply invoke maxBlobs ctx pre tx
  let (state, got) := match result with
    | .error err => (pre, some err)
    | .ok r => (r.state, none)
  let exceptionOk := match want, got with
    | none, none => true
    | some allowed, some actual => (allowed.splitOn "|").contains actual
    | _, _ => false
  if !exceptionOk then throw s!"exception {got.getD "valid"}, expected {want.getD "valid"}"
  if let .ok r := result then
    if let some receipt := opt post "receipt" then
      let expectedGas ← number receipt "cumulativeGasUsed"
      if r.gasUsed != expectedGas then throw s!"gas used {r.gasUsed}, expected {expectedGas}"
      if let some status := opt receipt "status" then
        let success ← status.getBool?
        if r.success != success then throw s!"receipt success {r.success}, expected {success}"
  let hash := Trie.stateRoot state
  let expectedHash ← field post "hash" >>= bytes
  if hash != expectedHash then
    let detail ← match opt post "state" with
      | some dump => stateDifference state dump
      | none => pure "no state dump"
    throw s!"state 0x{Hex.ofBytes hash}, expected 0x{Hex.ofBytes expectedHash} ({detail})"
  let logs := Keccak.hash (Trie.list (state.logs.map fun l => Trie.encodeLog l.address l.topics l.data))
  let expectedLogs ← field post "logs" >>= bytes
  if logs != expectedLogs then throw s!"logs 0x{Hex.ofBytes logs}, expected 0x{Hex.ofBytes expectedLogs}"

structure Stats where
  passed : Nat := 0
  failed : Nat := 0
  outside : Nat := 0
  errors : Nat := 0
  deriving Inhabited

def Stats.add (a b : Stats) : Stats :=
  ⟨a.passed + b.passed, a.failed + b.failed, a.outside + b.outside, a.errors + b.errors⟩

private def forkOf? (name : String) : Option Fork := match name with
  | "ConstantinopleFix" => some .petersburg
  | "Paris" => some .merge
  | _ => Fork.all.find? fun f => (f.name.replace "_" "").toLower == name.toLower

def file (invoke : Transaction.Invoke) (path : System.FilePath) (tier : Tier) (stats : Stats) : IO Stats := do
  let errors := stats.errors + 1
  let mut stats := stats
  let doc ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  for (name, fixture) in (← IO.ofExcept doc.getObj?).toList do
    let .ok post := field fixture "post" >>= Json.getObj? | do
      IO.eprintln s!"ERROR {path} {name} missing or invalid post"
      stats := {stats with errors}
      continue
    let mut prepared : Option (State × Json × Json) := none
    for (forkName, cases) in post.toList do
      -- A malformed fork must not unwind earlier results back to the worker.
      try
        let posts ← IO.ofExcept cases.getArr?
        if forkName == "Amsterdam" then
          stats := {stats with outside := stats.outside + posts.size}
        else
          let some f := forkOf? forkName | throw (IO.userError s!"unknown fork {forkName}")
          if prepared.isNone then
            prepared := some (← IO.ofExcept (field fixture "pre" >>= parsePre),
              ← IO.ofExcept (field fixture "env"), ← IO.ofExcept (field fixture "transaction"))
          let some (pre, env, tx) := prepared | throw (IO.userError "missing fixture context")
          let (ctx, maxBlobs) ← IO.ofExcept (context f tier forkName env ((opt fixture "config").getD .null))
          for i in [:posts.size] do
            match checkPost invoke maxBlobs ctx pre tx posts[i]! with
            | .ok _ => stats := {stats with passed := stats.passed + 1}
            | .error e =>
              if stats.failed < 20 then IO.eprintln s!"FAIL {path} {name} {forkName}[{i}] {e}"
              stats := {stats with failed := stats.failed + 1}
      catch e =>
        IO.eprintln s!"ERROR {path} {name} {forkName} {e}"
        stats := {stats with errors}
  return stats

end Guillotine.Fixture
