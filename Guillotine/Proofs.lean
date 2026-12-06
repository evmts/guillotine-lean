import GuillotineSpec.Evm

namespace Guillotine.Proofs
open GuillotineSpec GuillotineSpec.Evm

/-- Every successful result push in the interpreter stays within 1024 slots and
    leaves exactly the initial gas less its charge. -/
theorem pushWord_invariants (fr next : Frame) (s s' : State) (cost : Nat)
    (rest : Array U256) (v : U256) (h : pushWord fr s cost rest v = .next next s') :
    next.sp ≤ 1024 ∧ next.gas + cost = fr.gas ∧ next.gas ≤ fr.gas := by
  unfold pushWord at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      simp only [Frame.sp, Array.size_push]
      unfold stackLimit at *
      omega

/-- Forwarded gas excludes the stipend, which is covered by the transfer charge. -/
theorem forwarded_le (f : Fork) (available request actual : Nat)
    (h : Gas.callForwardedGas f available request = some actual) : actual ≤ available := by
  unfold Gas.callForwardedGas at h
  split at h
  · cases h
    omega
  · split at h
    · cases h
    · cases h
      omega
end Guillotine.Proofs

namespace Guillotine.Proofs
open GuillotineSpec

/-- The finite sequence of decoded instructions between two byte offsets. -/
private inductive Walk (code : Bytes) : Nat → Nat → Prop where
  | stop (pc : Nat) : Walk code pc pc
  | advance {pc dest : Nat} : pc < code.size →
      Walk code (pc+1+Bytecode.pushSize (Bytes.getZ code pc)) dest → Walk code pc dest

private theorem Walk.ordered {code : Bytes} {pc dest : Nat}
    (path : Walk code pc dest) : pc ≤ dest := by
  induction path with
  | stop => omega
  | advance _ _ ih => omega

private theorem Walk.extend {code : Bytes} {pc dest : Nat} (path : Walk code pc dest)
    (bound : dest < code.size) :
    Walk code pc (dest+1+Bytecode.pushSize (Bytes.getZ code dest)) := by
  induction path with
  | stop => exact .advance bound (.stop _)
  | advance h _ ih => exact .advance h (ih bound)

private theorem walkFromStart {code : Bytes} {dest : Nat} (valid : Boundary code dest) :
    Walk code 0 dest := by
  induction valid with
  | start => exact .stop 0
  | next _ bound ih => exact ih.extend bound

private theorem scanTo_complete {code : Bytes} {pc dest : Nat} (path : Walk code pc dest)
    (bound : dest < code.size) (byte : Bytes.getZ code dest = 0x5b)
    (fuel : Nat) (enough : dest-pc < fuel) : scanTo code dest fuel pc = true := by
  induction path generalizing fuel with
  | stop n =>
    cases fuel with
    | zero => omega
    | succ fuel => simp [scanTo, Nat.not_le_of_gt bound, byte]
  | @advance pc dest h rest ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have ordered := rest.ordered
      have smaller : pc < dest := by omega
      simp only [scanTo, decide_eq_false (Nat.not_le_of_gt h),
                 decide_eq_false (by omega : ¬pc > dest), Bool.false_or, Bool.false_eq_true,
                 ite_false, beq_eq_false_iff_ne.mpr (Nat.ne_of_lt smaller)]
      exact ih bound byte fuel (by omega)

/-- Acceptance by the lazy runtime decoder exactly characterizes in-bounds
    JUMPDEST instructions, including code ending in truncated PUSH data. -/
theorem valid_jump_iff {code : Bytes} {dest : Nat} : lazyDest code dest = true ↔
    Boundary code dest ∧ dest < code.size ∧ Bytes.getZ code dest = 0x5b := by
  constructor
  · exact lazyDest_sound
  · rintro ⟨valid, bound, byte⟩
    have found := scanTo_complete (walkFromStart valid) bound byte (dest+1) (by omega)
    simp [lazyDest, byte, found]
end Guillotine.Proofs
