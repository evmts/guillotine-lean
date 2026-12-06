import Guillotine

/-! Prints the axioms behind every public theorem. `scripts/check_proofs.sh`
    fails on `sorryAx` and on any axiom outside Lean's three standard ones. -/

open Guillotine

#print axioms U256.toNat_lt
#print axioms U256.toNat_ofNat
#print axioms U256.toNat_add
#print axioms U256.toNat_sub
#print axioms toUSize_toNat_le
#print axioms lt_of_lt_toUSize
#print axioms window_lt
#print axioms Stack.size_uset
#print axioms Stack.size_push
#print axioms Stack.size_shrink_le
#print axioms scanTo_sound
#print axioms lazyDest_sound
#print axioms Proofs.valid_jump_iff
#print axioms Proofs.pushWord_invariants
#print axioms Proofs.forwarded_le
