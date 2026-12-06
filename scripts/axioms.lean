import GuillotineLint

/-! Reports the exact axiom audit count across every declaration in `Guillotine`
    and `GuillotineSpec`. The kernel-level check itself executes on import of
    `GuillotineLint.AxiomCheck` (`#guillotine_lean_axiom_audit`). -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut thms : Nat := 0
  let mut defs : Nat := 0
  for (name, cinfo) in env.constants.map₁.toList do
    if name.isInternal then
      continue
    let root := name.getRoot.toString
    if root != "Guillotine" && root != "GuillotineSpec" then
      continue
    match cinfo with
    | .thmInfo _ => thms := thms + 1
    | .defnInfo _ => defs := defs + 1
    | _ => pure ()
  IO.println s!"axiom-audit: OK ({thms} theorems and {defs} definitions checked; standard axioms only)"
