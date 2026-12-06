#!/usr/bin/env bash
# Inside the container: reject sorry, custom axioms and unchecked escape hatches.
set -euo pipefail
if grep -rnE '\bsorry\b|^\s*(private |protected )?axiom\b|native_decide|implemented_by|\bunsafe\b|lcProof|unsafeCast' \
    --include='*.lean' Guillotine GuillotineSpec Guillotine.lean Bench.lean Eest.lean Tests.lean; then
  echo "forbidden construct found" >&2
  exit 1
fi
out=$(lake env lean scripts/axioms.lean)
echo "$out"
theorems=$(grep -c '#print axioms' scripts/axioms.lean)
reported=$(echo "$out" | grep -c "depends on axioms\|does not depend on any axioms")
if [[ "$theorems" != "$reported" ]]; then echo "expected $theorems axiom reports, got $reported" >&2; exit 1; fi
extra=$(echo "$out" | tr -d '\n' | grep -oE '\[[^]]*\]' | tr ',' '\n' | tr -d '[] ' | sort -u | grep -vE '^(propext|Classical\.choice|Quot\.sound)$' || true)
if [[ -n "$extra" ]]; then echo "non-standard axioms: $extra" >&2; exit 1; fi
echo "proof audit passed: $theorems theorems, standard axioms only, no sorry"
