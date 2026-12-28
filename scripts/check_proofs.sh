#!/usr/bin/env bash
# Inside the container: enforce Trail of Bits `writing-lean-proofs` gates:
#   1. Comment-aware static proof hygiene + unit tests (`check_lean_hygiene.py`).
#   2. Repository-wide kernel axiom & vacuity audit (`lake build GuillotineLint`).
#   3. Exact theorem/definition count report (`scripts/axioms.lean`).
#   4. Prove-it-can-fail negative gate tests (`scripts/test_lean_gates.py`).
set -euo pipefail

echo "==> [1/4] Static Lean 4 proof hygiene & unit tests"
python3 -B scripts/check_lean_hygiene.py --stats
python3 -B -m unittest -v scripts/test_check_lean_hygiene.py scripts/test_check_lean_hygiene_syntax.py

echo "==> [2/4] Kernel axiom & vacuity audit (GuillotineLint)"
lake build GuillotineLint guillotine-lean-bench guillotine-lean-eest guillotine-lean-test
# Each executable defines a root-level main. PrecompileTests is in the library manifest.
for module in Bench Eest Tests; do
  printf 'import GuillotineLint.AxiomCheck\nimport %s\n#audit_executable %s\n' "$module" "$module" |
    lake env lean --stdin
done

echo "==> [3/4] Axiom audit summary"
lake env lean scripts/axioms.lean

echo "==> [4/4] Prove-it-can-fail Lean 4 kernel & linter gate tests"
python3 -B -m unittest -v scripts/test_lean_gates.py
