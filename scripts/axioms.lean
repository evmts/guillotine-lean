import GuillotineLint

open Lean in
run_cmd do
  let (thms, defs) ← GuillotineLint.auditProject
  logInfo m!"axiom-audit: OK ({thms} theorems and {defs} definitions checked, standard axioms only)"
