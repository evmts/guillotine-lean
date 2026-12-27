import Guillotine.Trace
import Guillotine.Trie

open Guillotine GuillotineSpec Evm Lean

namespace Bench

inductive TraceMode where
  | fleet | eip3155 | profile
  deriving BEq

structure Options where
  path : String := ""
  mode : String := "warm"
  warmup : Nat := 20
  minimum : Nat := 15
  maximum : Nat := 200
  targetMs : Nat := 1500
  trace : Option (TraceMode × String) := none

private def options : List String → Options → Except String Options
  | [], o =>
    if o.path.isEmpty || o.minimum == 0 || o.maximum < o.minimum then
      .error "expected --workload FILE and 1 ≤ min-samples ≤ max-samples"
    else pure o
  | flag :: value :: rest, o => do
    let o ← match flag with
      | "--workload" => pure {o with path := value}
      | "--engine" => if value == Trace.engine then pure o else throw "unknown engine"
      | "--mode" => if value == "cold" || value == "warm" then pure {o with mode := value} else throw "invalid mode"
      | "--trace" | "--trace-eip3155" | "--trace-profile" => do
        if o.trace.isSome then throw "choose a single trace destination"
        let kind : TraceMode := if flag == "--trace-profile" then .profile
          else if flag == "--trace-eip3155" then .eip3155 else .fleet
        pure {o with trace := some (kind,value)}
      | "--warmup" | "--min-samples" | "--max-samples" | "--target-ms" => do
        let some n := value.toNat? | throw s!"invalid value for {flag}"
        if n > 10000000 then throw s!"{flag} exceeds 10000000"
        match flag with
        | "--warmup" => pure {o with warmup := n}
        | "--min-samples" => pure {o with minimum := n}
        | "--max-samples" => pure {o with maximum := n}
        | _ => pure {o with targetMs := n}
      | _ => throw s!"unknown option {flag}"
    options rest o
  | [k], _ =>
    if ["--workload", "--engine", "--mode", "--trace", "--trace-eip3155", "--trace-profile",
        "--warmup", "--min-samples", "--max-samples", "--target-ms"].contains k then
      .error s!"missing value for {k}"
    else .error s!"unknown option {k}"

private def number (j : Json) : Except String Nat := do
  if let .ok n := j.getNat? then return n
  let s ← j.getStr?
  if s.startsWith "0x" then
    let digits := (s.drop 2).toString
    if !digits.isEmpty then
      if let some n := Hex.parseNat digits then return n
  else if let some n := s.toNat? then return n
  throw s!"invalid quantity {s}"

private def num (j : Json) (k : String) := j.getObjVal? k >>= number

private def numOr (j : Json) (k : String) (fallback := 0) : Except String Nat :=
  match j.getObjVal? k with
  | .ok v => number v
  | .error _ => pure fallback

private def bytes (j : Json) (k : String) : Except String Bytes := do
  let .ok v := j.getObjVal? k | return .empty
  let s ← v.getStr?
  if s.startsWith "0x" && s != "0x-" then
    if let some b := Hex.parseBytes ((s.drop 2).toString) then return b
  throw s!"invalid byte string for {k}"

structure Workload where
  name : String
  ctx : Ctx
  pre : State
  frame : Frame
  gas : Nat
  intrinsic : Nat
  floor : Nat

private def prepare (j : Json) (mode : String) (raw : Bool) : Except String Workload := do
  let name ← (← j.getObjVal? "name").getStr?
  let forkName ← (← j.getObjVal? "hardfork").getStr?
  let canonicalFork := if forkName.toUpper == "PARIS" then "MERGE" else forkName.toUpper
  let some fork := Fork.ofName canonicalFork | throw s!"unknown hardfork {forkName}"
  let tx ← j.getObjVal? "tx"
  let block ← j.getObjVal? "block"
  let origin ← num tx "caller"
  let to ← num tx "to"
  let gas ← num tx "gas_limit"
  let value ← numOr tx "value"
  let coinbase ← numOr block "coinbase"
  let input ← bytes tx "input"
  let mut accounts := []
  let mut storage := []
  let mut schedules := []
  for account in ← (← j.getObjVal? "accounts").getArr? do
    let addr ← num account "address"
    let code ← bytes account "code"
    accounts := (addr, {balance := ← numOr account "balance", nonce := ← numOr account "nonce", code : Account}) :: accounts
    if mode == "warm" && !raw && !code.isEmpty then
      if !schedules.any (fun pair => pair.1 == (fork, code)) then
        schedules := ((fork, code), (compileAll (fork.atLeast .constantinople) code).1) :: schedules
    let slots := (account.getObjVal? "storage").toOption.getD (.arr #[])
    match slots with
    | .obj obj =>
      for (k,v) in obj.toList do storage := ((addr, ← number (.str k)), ← number v) :: storage
    | .arr arr =>
      for pair in arr do
        storage := ((addr, ← number (← pair.getArrVal? 0)), ← number (← pair.getArrVal? 1)) :: storage
    | _ => throw "invalid storage"
  let ctx : Ctx := {
    fork, schedules, tier := if raw then .tier0 else .adaptive, origin, coinbase, gasPrice := ← numOr tx "gas_price",
    timestamp := ← numOr block "timestamp", number := ← numOr block "number", difficulty := ← numOr block "difficulty",
    prevRandao := ← numOr block "prevrandao", gasLimit := ← num block "gas_limit",
    chainId := ← numOr block "chain_id", baseFee := ← numOr block "basefee", blobBaseFee := 1 }
  let mut pre := State.ofLists accounts storage
  if fork.atLeast .berlin then pre := (pre.warmAddr origin).warmAddr to
  if fork.atLeast .shanghai then pre := pre.warmAddr coinbase
  let mut intrinsic := Gas.intrinsicGas fork input false
  if let .ok entries := tx.getObjVal? "access_list" then
    for a in ← entries.getArr? do
      let addr ← num a "address"
      pre := pre.warmAddr addr
      let keys ← (a.getObjVal? "storageKeys" <|> a.getObjVal? "storage_keys") >>= Json.getArr?
      for key in keys do pre := pre.warmSlot addr (← number key)
      intrinsic := intrinsic + 2400 + 1900 * keys.size
  let code := pre.code to
  let frame : Frame := {code, gas := gas-intrinsic, address := to, caller := origin,
                        value, calldata := input, isStatic := false}
  return {name, ctx, pre, frame, gas, intrinsic, floor := Gas.calldataFloorGas fork (Gas.calldataTokens fork input)}

structure Result where
  ok : Bool
  gasUsed : Nat
  out : Bytes
  deriving BEq, Inhabited

private def settle (w : Workload) (o : Outcome) (s : State) : Result :=
  let refund := if o.status == .success then s.refund.toNat else 0
  let left := Gas.applyRefund w.ctx.fork w.gas o.gasLeft refund
  ⟨o.status == .success, max w.floor (w.gas-left), o.output⟩

/-- Once admitted, neither the calldata floor nor net consumption can exceed the limit. -/
private theorem settle_gasUsed_le (w : Workload) (o : Outcome) (s : State)
    (admitted : max w.intrinsic w.floor ≤ w.gas) : (settle w o s).gasUsed ≤ w.gas := by
  simp only [settle]
  omega

@[inline] private def dispatch [Monad m] {α : Type} (vm : Ctx → Nat → Frame → State → m (Outcome × State))
    (precompile : Nat → m Unit) (w : Workload) (finish : Result → State → α) : m α := do
  if w.gas < max w.intrinsic w.floor then return finish ⟨false, w.gas, .empty⟩ w.pre
  let fr := w.frame
  if w.pre.balance fr.caller < fr.value then
    return finish (settle w ⟨.failure, fr.gas, .empty, "insufficient balance"⟩ w.pre) w.pre
  let st := openCall w.ctx.fork w.pre fr.caller fr.address fr.value
  if let some outcome := precompileOutcome w.ctx.fork fr.address fr.gas fr.calldata then
    precompile fr.address
    return finish (settle w outcome st) st
  let (fr,st) := match delegateTarget w.ctx.fork fr.code with
    | some a => ({fr with code := delegatedCode w.ctx.fork st a}, st.warmAddr a)
    | none => (fr,st)
  let (o,s) ← vm w.ctx (fr.gas + 1040) fr st
  return finish (settle w o s) s

/-- Specializing to Id selects the uninstrumented native interpreter in timed samples. -/
private def execute (w : Workload) : Result :=
  Id.run (dispatch Evm.run (fun _ => pure ()) w (fun r _ => r))

private def observed (w : Workload) (record : Event → IO Unit) : IO Result :=
  dispatch (Evm.runObserved record) (fun a => record (.precompile a)) w (fun r _ => r)

/-- Reading the input reference inside the clock interval keeps the compiler from
    sharing a pure interpreter result across repeated samples. -/
@[noinline] private def timed (input : IO.Ref Workload) (output : IO.Ref Result) : IO Nat := do
  let t ← IO.monoNanosNow
  output.set (execute (← input.get))
  return (← IO.monoNanosNow) - t

private def fields (w : Workload) (r : Result) := Trace.summary w.name r.ok r.gasUsed r.out

private def sample (opts : Options) (w : Workload) : IO Unit := do
  let input ← IO.mkRef w
  let reference := execute w
  let out ← IO.mkRef reference
  let mut total := 0
  let mut ns := #[]
  for i in [:opts.warmup + opts.maximum] do
    let dt ← timed input out
    unless (← out.get) == reference do throw <| IO.userError "inconsistent execution"
    if i >= opts.warmup then
      ns := ns.push dt
      total := total + dt
      if ns.size >= opts.minimum && total >= opts.targetMs * 1000000 then break
  ns := ns.qsort (· < ·)
  let n := ns.size
  let median : JsonNumber := ⟨5 * ((ns[(n-1)/2]! + ns[n/2]! : Nat) : Int), 1⟩
  let mean : JsonNumber := ⟨((100*total + n/2)/n : Nat), 2⟩
  IO.println (Json.mkObj ((fields w (← out.get)) ++ [
    ("status",toJson "ok"), ("mode", toJson opts.mode), ("median_ns", .num median), ("mean_ns", .num mean),
    ("p95_ns", toJson ns[(95*n-1)/100]!), ("samples", toJson n)])).compress

private def traced (mode : String) (kind : TraceMode) (w : Workload) (out : IO.FS.Stream) : IO Unit := do
  if kind == .profile then
    let reference := execute w
    let result ← IO.mkRef reference
    let wall ← timed (← IO.mkRef w) result
    let counters ← IO.mkRef ({} : Trace.Counters)
    let r ← observed w (Trace.count counters)
    unless r == reference && r == (← result.get) do throw <| IO.userError "instrumentation changed the result"
    let c ← counters.get
    unless c.tier0 + c.tier1 == c.total do throw <| IO.userError "inconsistent opcode and dispatch counts"
    out.putStrLn (Trace.profile w.ctx.fork c mode wall (fields w r)).compress
  else if kind == .eip3155 then
    let record := Trace.writeEipStep w.ctx.fork out
    let (r,s) ← dispatch (Evm.runObserved record) (fun a => record (.precompile a)) w Prod.mk
    let state := if r.ok then finalizeTxState w.ctx.fork s else w.pre
    out.putStrLn (Json.mkObj [
      ("stateRoot", toJson (Trace.hexBytes (Trie.stateRoot state))),
      ("gasUsed", toJson (Trace.quantity r.gasUsed)), ("output", toJson (Trace.hexBytes r.out)),
      ("pass", toJson r.ok), ("fork", toJson w.ctx.fork.name)]).compress
  else
    let seq ← IO.mkRef 0
    let r ← observed w (Trace.writeStep w.ctx.fork out seq)
    out.putStrLn (Json.mkObj ((fields w r) ++ [("summary", toJson true), ("steps", toJson (← seq.get))])).compress
  out.flush

def main (args : List String) : IO UInt32 := do
  let opts ← match options args {} with
    | .ok o => pure o
    | .error msg => do IO.eprintln msg; return 2
  let contents ← IO.FS.readFile opts.path
  let json ← IO.ofExcept (Json.parse contents)
  let w ← IO.ofExcept (prepare json opts.mode (opts.trace.any fun (kind,_) => kind != .profile))
  match opts.trace with
  | none => sample opts w
  | some (p, "-") => traced opts.mode p w (← IO.getStdout)
  | some (p, file) => IO.FS.withFile file .write fun h => traced opts.mode p w (.ofHandle h)
  return 0

end Bench

def main := Bench.main
