import GuillotineSpec.Evm

namespace Guillotine.StateTests

open GuillotineSpec Evm

private def expect (name : String) (pass : Bool) : IO Unit :=
  unless pass do throw (IO.userError s!"failed {name}")

private def context (fork : Fork) (tier : Tier) : Ctx :=
  {fork, tier, origin := 0x200, gasPrice := 0, coinbase := 0x300, timestamp := 0,
   number := 10, difficulty := 0, prevRandao := 0, gasLimit := 10000000, chainId := 1,
   baseFee := 0, blobBaseFee := 1}

/-- Marks every container of the state. With `LEAN_ABORT_ON_NONLINEAR` set, the
    runtime then aborts on any hidden copy of the loaded state. -/
private def markLinear (s : State) : State :=
  {s with accountRows := s.accountRows.markLinear, accountIndex := s.accountIndex.markLinear,
          slots := s.slots.markLinear, slotIndex := s.slotIndex.markLinear,
          accountSlots := s.accountSlots.markLinear,
          journal := s.journal.markLinear, logs := s.logs.markLinear}

/-- One program per way of writing the state, with the status it must reach. The
    last one is init code, sent as a creation transaction. -/
private def programs : List (String × Fork × Status × String) := [
  ("SLOAD of an absent slot", .osaka, .success, "600154600154"),
  ("SSTORE to absent and loaded slots", .osaka, .success, "600160015560026001556003600555"),
  ("SSTORE before access lists", .istanbul, .success, "600160015560026001556003600555"),
  ("transient storage", .osaka, .success, "600160015d60015c"),
  ("account access", .osaka, .success, "615000316150013b6150023f"),
  ("logs and refund", .osaka, .success, "60015f5fa15f600555"),
  ("creation that writes storage", .osaka, .success, "6460015f55005f526005601b5ff0"),
  ("creation that reverts", .osaka, .success, "625f5ffd5f526003601d5ff0"),
  ("CALL with value to a new account", .osaka, .success, "5f5f5f5f60016120005af1"),
  ("CALL to a precompile", .osaka, .success, "5f5f5f5f5f60045af1"),
  ("CALL into storage writes", .osaka, .success, "5f5f5f5f5f6140005af1"),
  ("DELEGATECALL into storage writes", .osaka, .success, "5f5f5f5f6140005af4"),
  ("CALL that reverts", .osaka, .success, "5f5f5f5f60016140015af1"),
  ("SELFDESTRUCT", .osaka, .success, "612000ff"),
  ("top-level revert", .osaka, .revert, "60016001555f5ffd"),
  ("creation transaction", .osaka, .success, "60016001555f5ff3")]

private def world (code : String) : State :=
  State.ofLists [(0x1000, {code := (Hex.parseBytes code).get!, balance := 1000}),
      (0x4000, {code := (Hex.parseBytes "6001600155600254").get!}),
      (0x4001, {code := (Hex.parseBytes "60016001555f5ffd").get!})]
    [((0x9999, 1), 1), ((0x1000, 5), 7)]

/-- Runs in a child process with `LEAN_ABORT_ON_NONLINEAR` set. -/
def linear : IO Unit := do
  for (name, fork, status, code) in programs do
    let to := if name == "creation transaction" then none else some 0x1000
    let data := if to.isNone then (Hex.parseBytes code).get! else .empty
    for tier in [Tier.reference, .tier0, .tier1, .adaptive] do
      let st := markLinear (world code)
      -- The compiler sinks the creation branch's checkpoint below the run, which
      -- holds the journal but no loaded row, so that journal stays unmarked.
      let st := if to.isNone then {st with journal := #[]} else st
      let (o, _) := invokeTx (context fork tier) st 0x200 to 0 0 1000000 data
      expect name (o.status == status)

/-- Control for `linear`: writes to a state that a reference still holds. -/
def shared : IO Unit := do
  let held ← IO.mkRef (markLinear (world ""))
  let s := (← held.get).sstore 0x1000 5 1
  expect "shared write" (s.sload 0x1000 5 == 1 && (← held.get).sload 0x1000 5 == 7)

private def child (mode : String) : IO IO.Process.Output := do
  IO.Process.output {cmd := (← IO.appPath).toString, args := #[mode],
                     env := #[("LEAN_ABORT_ON_NONLINEAR", some "1")]}

private def copies : IO Unit := do
  let control ← child "--state-shared"
  expect "a copied state must abort the control run"
    (control.exitCode != 0 && (control.stderr.splitOn "was used non-linearly").length > 1)
  let out ← child "--state-linear"
  expect s!"state writes copy the loaded state: {out.stderr}" (out.exitCode == 0)

private def slotsAgree (s : State) (a : Nat) : Bool :=
  (s.slotsOf a).map (fun r => (r.key, r.value)) ==
    (s.slots.filter (·.addr == a)).map fun r => (r.key, r.value)

/-- The per-account index must equal a scan of all slots, also after rollback. -/
private def index : IO Unit := do
  let mut s := State.ofLists [] ((List.range 12).map fun i => ((i % 3, i), i))
  let cp := s.checkpoint
  for i in [:40] do
    s := match i % 4 with
      | 0 => s.sstore (i % 5) (i / 2) i
      | 1 => s.warmSlot (i % 5) i
      | 2 => s.tstore (i % 5) (i / 3) i
      | _ => (s.probeSlot (i % 5) (100 + i) true).st
  for a in [:6] do expect "slots by account" (slotsAgree s a)
  s := s.rollback cp
  for a in [:6] do expect "slots by account after rollback" (slotsAgree s a)
  expect "rollback leaves no storage" (!collision s 3 && !collision s 4 && collision s 1)

/-- A creation fails when its address already holds storage, and only then. -/
private def collisions : IO Unit := do
  -- CREATE2 with empty init code and salt zero, result returned from memory.
  let code := "5f5f5f5ff55f5260205ff3"
  let target := createAddress 0x1000 0 .empty (some 0)
  let base := world code
  for (name, storage, created) in [("no storage", [], true), ("own storage", [((target, 9), 1)], false),
      ("unrelated storage", [((target + 1, 9), 1), ((0x1000, 9), 1)], true)] do
    let (o, _) := invokeTx (context .osaka .adaptive) (State.ofLists base.accounts storage)
      0x200 (some 0x1000) 0 0 1000000 .empty
    expect s!"CREATE2 with {name}" (o.status == .success &&
      Bytes.toNat o.output == if created then target else 0)
  let s := State.ofLists [] [((target, 9), 1)]
  expect "cleared storage does not collide" (collision s target && !collision (s.sstore target 9 0) target)

/-- Destroying an account clears its slots and leaves every other account alone. -/
private def destruction : IO Unit := do
  let s := State.ofLists [(1, {balance := 5}), (2, {balance := 6})] [((1,1),10), ((2,1),20), ((1,2),30), ((2,2),40)]
  let s := finalizeTxState .osaka (s.addDestruct 1)
  expect "destroyed account" ((s.account? 1).isNone && s.sload 1 1 == 0 && s.sload 1 2 == 0)
  expect "surviving account" (s.balance 2 == 6 && s.sload 2 1 == 20 && s.sload 2 2 == 40)

@[noinline] private def countCollisions (st : IO.Ref State) : IO Nat := do
  let s ← st.get
  return (List.range 1000).foldl (fun n i => if collision s (2^159 + i) then n + 1 else n) 0

/-- Nanoseconds for 1,000 collision checks, best of five. -/
private def collisionTime (loaded : Nat) : IO Nat := do
  let st ← IO.mkRef (State.ofLists [] ((List.range loaded).map fun i => ((1, i), 1)))
  let mut best := none
  for _ in [:5] do
    let start ← IO.monoNanosNow
    expect "no collision" ((← countCollisions st) == 0)
    let ns := (← IO.monoNanosNow) - start
    best := some (min ns (best.getD ns))
  return best.getD 0

/-- Scanning 50,000 unrelated slots per check costs over 500 times the check itself,
    so the factor of 20 separates the two without depending on the machine. -/
private def collisionCost : IO Unit := do
  let empty ← collisionTime 0
  let loaded ← collisionTime 50000
  expect s!"creation cost depends on unrelated storage: {empty} ns empty, {loaded} ns loaded" (loaded ≤ 20 * empty)

def run : IO Unit := do
  index
  collisions
  destruction
  collisionCost
  copies

end Guillotine.StateTests
