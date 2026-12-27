/-
  GuillotineLint.AxiomCheck

  Repository-wide kernel axiom audit and vacuity gate covering every declaration
  across `Guillotine` and `GuillotineSpec`.

  Enforces the Trail of Bits `writing-lean-proofs` soundness & vacuity rules:
    1. Every theorem and definition across `Guillotine` and `GuillotineSpec`
       depends ONLY on Lean's three standard axioms (`propext`, `Classical.choice`,
       `Quot.sound`) — zero `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`,
       `_native.bv_decide.*`, or custom axioms.
    2. Explicit module, flagship-theorem, and minimum-theorem-count vacuity
       anchors prevent misconfigured globs or silently emptied proof files.
-/
import Lean

namespace GuillotineLint

open Lean Elab Command

/-- The exact set of Lean 4 kernel axioms permitted across `guillotine-lean`. -/
def allowedStandardAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

/-- Modules that must be loaded in the environment (vacuity guard). -/
def requiredModules : List Name :=
  [ `Guillotine
  , `Guillotine.Analysis
  , `Guillotine.Digests
  , `Guillotine.Fixture
  , `Guillotine.Hot
  , `Guillotine.Memory
  , `Guillotine.Precompile
  , `Guillotine.PrecompileTests
  , `Guillotine.Proofs
  , `Guillotine.Stack
  , `Guillotine.StateTests
  , `Guillotine.Trace
  , `Guillotine.Transaction
  , `Guillotine.TransactionTests
  , `Guillotine.Trie
  , `Guillotine.TrieTests
  , `Guillotine.U256
  , `Guillotine.U256Tests
  , `Guillotine.Unchecked
  , `GuillotineSpec.Bytecode
  , `GuillotineSpec.Core
  , `GuillotineSpec.Evm
  , `GuillotineSpec.Gas
  , `GuillotineSpec.Hex
  , `GuillotineSpec.Keccak
  , `GuillotineSpec.Messaging
  , `GuillotineSpec.Rlp
  , `GuillotineSpec.State
  , `GuillotineSpec.Word256
  ]

/-- Flagship theorem anchors that must exist and pass kernel axiom auditing. -/
def flagshipAnchors : List Name :=
  [ `Guillotine.U256.toNat_lt
  , `Guillotine.U256.toNat_ofNat
  , `Guillotine.U256.toNat_add
  , `Guillotine.U256.toNat_sub
  , `Guillotine.U256.toNat_mulHigh
  , `Guillotine.U256.toNat_mulWide
  , `Guillotine.U256.toNat_mul
  , `Guillotine.U256.mul_eq_mulWide
  , `Guillotine.U256.toNat_addReduced
  , `Guillotine.U256.toNat_band
  , `Guillotine.U256.toNat_bor
  , `Guillotine.U256.toNat_bxor
  , `Guillotine.U256.toNat_bnot
  , `Guillotine.U256.ult_iff
  , `Guillotine.U256.slt_iff
  , `Guillotine.toUSize_toNat_le
  , `Guillotine.lt_of_lt_toUSize
  , `Guillotine.window_lt
  , `Guillotine.Stack.size_uset
  , `Guillotine.Stack.size_push
  , `Guillotine.Stack.size_shrink_le
  , `Guillotine.Stack.get_set_ne
  , `Guillotine.Memory.loadWordFast_eq_loadWord
  , `Guillotine.Memory.size_storeWord
  , `Guillotine.scanTo_sound
  , `Guillotine.lazyDest_sound
  , `Guillotine.fusionAt_high_bit_zero
  , `Guillotine.compileFrom_tags_sound
  , `Guillotine.arrive_sound
  , `Guillotine.Proofs.valid_jump_iff
  , `Guillotine.Proofs.pushWord_invariants
  , `Guillotine.Proofs.forwarded_le
  , `Guillotine.Proofs.u256_mul_eq_spec
  , `Guillotine.Proofs.memoryCost_mono
  , `Guillotine.Proofs.memoryExpansionGas_additive
  , `Guillotine.Proofs.jumpTo_sound
  ]

/-- Select by defining module, including private, generated and root-namespace
    declarations. The same checker also accepts the current module for gate tests. -/
def audit (modules anchors : List Name) (minThms minDefs : Nat) : CommandElabM (Nat × Nat) := do
  let env ← getEnv
  for m in modules do
    if m != env.mainModule && !env.header.moduleNames.contains m then
      throwError "GuillotineLint.AxiomCheck: required module `{m}` is not loaded"

  let mut missing := anchors
  let mut thmCount : Nat := 0
  let mut defCount : Nat := 0
  let mut violations : Array String := #[]
  let selected := env.header.moduleNames.map fun m => modules.contains m
  let current := modules.contains env.mainModule
  for (name, cinfo) in env.constants.toList do
    let included := match env.getModuleIdxFor? name with
      | some idx => selected[idx]!
      | none => current
    if !included then continue
    match cinfo with
    | .thmInfo _ =>
      thmCount := thmCount + 1
      missing := missing.erase name
    | .defnInfo _ => defCount := defCount + 1
    | .axiomInfo _ =>
      violations := violations.push s!"  {name}: forbidden custom axiom declaration"
    | _ => pure ()

    let axioms ← liftCoreM <| Lean.collectAxioms name
    let bad := axioms.filter fun ax => !allowedStandardAxioms.contains ax
    if !bad.isEmpty then
      violations := violations.push s!"  {name}: non-standard axioms {bad.toList}"

  if !violations.isEmpty then
    let shown := violations.toList.take 40
    let body := String.intercalate "\n" shown
    throwError "GuillotineLint.AxiomCheck: {violations.size} declaration(s) failed axiom audit:\n{body}"

  for anchor in missing do
    throwError "GuillotineLint.AxiomCheck: flagship theorem `{anchor}` is missing"
  if thmCount < minThms then
    throwError "GuillotineLint.AxiomCheck: vacuity check failed (checked only {thmCount} theorems < {minThms})"
  if defCount < minDefs then
    throwError "GuillotineLint.AxiomCheck: vacuity check failed (checked only {defCount} definitions < {minDefs})"
  return (thmCount, defCount)

def auditProject : CommandElabM (Nat × Nat) :=
  audit requiredModules flagshipAnchors 150 500

elab "#guillotine_lean_axiom_audit" : command => do
  discard auditProject

elab "#audit_executable " id:ident : command => do
  discard <| audit [id.getId] [] 0 1

end GuillotineLint
