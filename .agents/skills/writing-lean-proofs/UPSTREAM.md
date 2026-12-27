# Upstream Provenance

- **Source repository:** `trailofbits/skills` (`plugins/writing-lean-proofs/skills/writing-lean-proofs`)
- **Pinned commit:** `149d7b21f4067765b82e67029730b42d228ef4b4`
- **License:** CC-BY-SA-4.0 (see `LICENSE`)

## Enforcement in `evmts/guillotine-lean`

- **Lean 4.35.0 linters & `-DwarningAsError=true`:** configured in `lakefile.lean` (`leanOptions`) covering all 11 Lean 4.35 core/extra linters (`unusedVariables`, `unusedSimpArgs`, `deprecated`, `unnecessarySimpa`, `unnecessaryRwa`, `unusedRCasesPattern`, `tactic.unusedName`, `extra.unreachableTactic`, `extra.dupNamespace`, `extra.unusedDecidableInType`, `loopingSimpArgs`).
- **Repository-wide kernel axiom audit:** `GuillotineLint/AxiomCheck.lean` (checked by `lake build GuillotineLint` and `scripts/check_proofs.sh`) runs `Lean.collectAxioms` across every declaration in `Guillotine` and `GuillotineSpec` with vacuity anchors, permitting strictly `[propext, Classical.choice, Quot.sound]`.
- **Static hygiene & mirror parity:** `scripts/check_lean_hygiene.py` (tested by `scripts/test_check_lean_hygiene.py`) blocks `sorry`, `admit`, `axiom`, `native_decide`, `decide +native`, `bv_decide`, `implemented_by`, `unsafe`, `lcProof`, `unsafeCast`, unscoped resource/linter `set_option`, and skill-mirror drift.
- **Prove-it-can-fail negative gate tests:** `scripts/test_lean_gates.py` runs live Lean 4.35 kernel + linter tests inside the Cloudflare Container (`./scripts/cf_run.sh`) confirming deliberate violations fail and clean proofs pass.
