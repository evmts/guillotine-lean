import GuillotineSpec.Evm

namespace Guillotine.Proofs
open GuillotineSpec GuillotineSpec.Evm

/-- Every successful result push in the interpreter stays within 1024 slots and
    leaves exactly the initial gas less its charge. -/
theorem pushWord_invariants (fr next : Frame) (s s' : State) (cost : Nat)
    (rest : Stack) (v : U256) (h : pushWord fr s cost rest v = .next next s') :
    next.sp ≤ 1024 ∧ next.gas + cost = fr.gas ∧ next.gas ≤ fr.gas := by
  unfold pushWord at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      simp only [Frame.sp, Stack.size_push]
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

/-! ### Runtime `U256` ↔ `GuillotineSpec.Word256` equivalence -/

theorem u256_add_eq_spec (x y : U256) :
    (U256.add x y).toNat = Word256.add x.toNat y.toNat :=
  U256.toNat_add x y

theorem u256_sub_eq_spec (x y : U256) :
    (U256.sub x y).toNat = Word256.sub x.toNat y.toNat := by
  rw [U256.toNat_sub]
  unfold Word256.sub Word256.norm Word256.size
  rw [Nat.mod_eq_of_lt (U256.toNat_lt y)]
  have hy : y.toNat < 2 ^ 256 := U256.toNat_lt y
  change (x.toNat + 2 ^ 256 - y.toNat) % 2 ^ 256 = (x.toNat + (2 ^ 256 - y.toNat)) % 2 ^ 256
  congr 1
  omega

theorem u256_mul_eq_spec (x y : U256) :
    (U256.mul x y).toNat = Word256.mul x.toNat y.toNat :=
  U256.toNat_mul x y

theorem u256_neg_eq_spec (x : U256) :
    x.neg.toNat = Word256.neg x.toNat := by
  rw [U256.toNat_neg]
  unfold Word256.neg Word256.norm Word256.size
  rw [Nat.mod_eq_of_lt (U256.toNat_lt x)]

theorem u256_abs_eq_spec (x : U256) :
    x.abs.toNat = Word256.abs x.toNat := by
  rw [U256.toNat_abs]
  unfold Word256.abs Word256.isNeg Word256.signBit Word256.neg Word256.norm Word256.size
  rw [Nat.mod_eq_of_lt (U256.toNat_lt x)]
  simp only [decide_eq_true_eq]

theorem u256_bnot_eq_spec (x : U256) :
    (U256.bnot x).toNat = Word256.not x.toNat := by
  rw [U256.toNat_bnot]
  unfold Word256.not Word256.maxU Word256.norm Word256.size
  rw [Nat.mod_eq_of_lt (U256.toNat_lt x)]

theorem u256_band_eq_spec (x y : U256) :
    (U256.band x y).toNat = Word256.and x.toNat y.toNat :=
  U256.toNat_band x y

theorem u256_bor_eq_spec (x y : U256) :
    (U256.bor x y).toNat = Word256.or x.toNat y.toNat :=
  U256.toNat_bor x y

theorem u256_bxor_eq_spec (x y : U256) :
    (U256.bxor x y).toNat = Word256.xor x.toNat y.toNat :=
  U256.toNat_bxor x y

theorem u256_ult_eq_spec (x y : U256) :
    (U256.ofBool (U256.ult x y)).toNat = Word256.lt x.toNat y.toNat := by
  rw [U256.toNat_ofBool]
  unfold Word256.lt Word256.ofBool
  by_cases h : x.toNat < y.toNat
  · simp only [(U256.ult_iff x y).mpr h, h, decide_true, ↓reduceIte]
  · have hf : U256.ult x y = false := Bool.eq_false_iff.mpr (fun ht => h ((U256.ult_iff x y).mp ht))
    simp only [hf, h, decide_false, Bool.false_eq_true, ↓reduceIte]

theorem u256_slt_eq_spec (x y : U256) :
    (U256.ofBool (U256.slt x y)).toNat = Word256.slt x.toNat y.toNat := by
  rw [U256.toNat_ofBool]
  unfold Word256.slt Word256.ofBool Word256.toInt Word256.isNeg Word256.signBit Word256.size
  simp only [decide_eq_true_eq]
  by_cases h : (if x.toNat ≥ 2 ^ 255 then (x.toNat : Int) - (2 ^ 256 : Nat) else (x.toNat : Int)) <
      (if y.toNat ≥ 2 ^ 255 then (y.toNat : Int) - (2 ^ 256 : Nat) else (y.toNat : Int))
  · have ht : U256.slt x y = true := (U256.slt_iff x y).mpr h
    simp only [ht, h, ↓reduceIte]
  · have hf : U256.slt x y = false := Bool.eq_false_iff.mpr (fun ht => h ((U256.slt_iff x y).mp ht))
    simp only [hf, h, Bool.false_eq_true, ↓reduceIte]

theorem u256_eq_eq_spec (x y : U256) :
    (U256.ofBool (U256.eq x y)).toNat = Word256.eq x.toNat y.toNat := by
  rw [U256.toNat_ofBool]
  unfold Word256.eq Word256.ofBool
  by_cases h : x.toNat = y.toNat
  · have heq : x = y := U256.eq_of_toNat_eq h
    simp only [(U256.eq_iff x y).mpr heq, h, beq_self_eq_true, ↓reduceIte]
  · have hf : U256.eq x y = false := Bool.eq_false_iff.mpr (fun ht => h (congrArg U256.toNat ((U256.eq_iff x y).mp ht)))
    have hbf : (x.toNat == y.toNat) = false := beq_eq_false_iff_ne.mpr h
    simp only [hf, hbf, Bool.false_eq_true, ↓reduceIte]

theorem u256_isZero_eq_spec (x : U256) :
    (U256.ofBool x.isZero).toNat = Word256.iszero x.toNat := by
  rw [U256.toNat_ofBool]
  unfold Word256.iszero Word256.ofBool
  by_cases h : x.toNat = 0
  · simp only [(U256.isZero_iff x).mpr h, h, beq_self_eq_true, ↓reduceIte]
  · have hf : x.isZero = false := Bool.eq_false_iff.mpr (fun ht => h ((U256.isZero_iff x).mp ht))
    have hbf : (x.toNat == 0) = false := beq_eq_false_iff_ne.mpr h
    simp only [hf, hbf, Bool.false_eq_true, ↓reduceIte]

/-! ### Gas, refund, memory, and interpreter step invariants -/

/-- Yellow Paper quadratic memory cost is monotone in word count. -/
theorem memoryCost_mono {w1 w2 : Nat} (h : w1 ≤ w2) :
    Gas.memoryCost w1 ≤ Gas.memoryCost w2 := by
  unfold Gas.memoryCost
  have hsq : w1 * w1 ≤ w2 * w2 := Nat.mul_le_mul h h
  have hdiv : w1 * w1 / 512 ≤ w2 * w2 / 512 := Nat.div_le_div_right hsq
  omega

/-- Shrinking or keeping the same memory size incurs zero expansion gas. -/
theorem memoryExpansionGas_zero_of_le {curBytes newBytes : Nat} (h : newBytes ≤ curBytes) :
    Gas.memoryExpansionGas curBytes newBytes = 0 := by
  simp [Gas.memoryExpansionGas, h]

/-- Sequential memory expansions telescope cleanly into a single expansion. -/
theorem memoryExpansionGas_additive {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    Gas.memoryExpansionGas a b + Gas.memoryExpansionGas b c = Gas.memoryExpansionGas a c := by
  unfold Gas.memoryExpansionGas
  have hwab : Gas.words a ≤ Gas.words b := by unfold Gas.words; omega
  have hwbc : Gas.words b ≤ Gas.words c := by unfold Gas.words; omega
  have hcab : Gas.memoryCost (Gas.words a) ≤ Gas.memoryCost (Gas.words b) := memoryCost_mono hwab
  have hcbc : Gas.memoryCost (Gas.words b) ≤ Gas.memoryCost (Gas.words c) := memoryCost_mono hwbc
  by_cases h1 : b ≤ a <;> by_cases h2 : c ≤ b
  · have h3 : c ≤ a := by omega
    simp only [h1, h2, h3, ↓reduceIte, Nat.add_zero]
  · have hba : b = a := by omega
    subst hba
    simp only [Nat.le_refl, h2, ↓reduceIte, Nat.zero_add]
  · have hcb : c = b := by omega
    subst hcb
    simp only [h1, Nat.le_refl, ↓reduceIte, Nat.add_zero]
  · have h3 : ¬ c ≤ a := by omega
    simp only [h1, h2, h3, ↓reduceIte]
    omega

/-- EIP-3529 / pre-London refund caps never exceed either the counter or the gas-used fraction. -/
theorem refundCap_bounds (f : Fork) (gasUsed refundCounter : Nat) :
    Gas.refundCap f gasUsed refundCounter ≤ refundCounter ∧
    Gas.refundCap f gasUsed refundCounter ≤ gasUsed / (if f.atLeast .london then 5 else 2) :=
  ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

/-- Applying the capped refund never returns more gas than the transaction gas limit. -/
theorem applyRefund_le_gasLimit (f : Fork) (gasLimit gasLeft refundCounter : Nat) :
    Gas.applyRefund f gasLimit gasLeft refundCounter ≤ gasLimit :=
  Nat.min_le_left _ _

/-- `pushResult` inherits `pushWord`'s 1024-slot stack bound and exact gas deduction. -/
theorem pushResult_invariants (fr next : Frame) (s s' : State) (cost popped : Nat)
    (rest : Stack) (v : Nat) (h : pushResult fr s cost popped rest v = .next next s') :
    next.sp ≤ 1024 ∧ next.gas + cost = fr.gas ∧ next.gas ≤ fr.gas :=
  pushWord_invariants fr next s s' cost rest (U256.ofNat v) h

/-- `pushConst` inherits `pushWord`'s 1024-slot stack bound and exact gas deduction. -/
theorem pushConst_invariants (fr next : Frame) (s s' : State) (cost v : Nat)
    (h : pushConst fr s cost v = .next next s') :
    next.sp ≤ 1024 ∧ next.gas + cost = fr.gas ∧ next.gas ≤ fr.gas :=
  pushWord_invariants fr next s s' cost fr.stack (U256.ofNat v) h

/-- Any taken `jumpTo` step from a sound tag table lands on a kernel-valid in-bounds
    JUMPDEST boundary and preserves `TagsJumpSound`. -/
theorem jumpTo_sound (ctx : Ctx) (fr next : Frame) (st st' : State)
    (cost dest : Nat) (rest : Stack)
    (htags : TagsJumpSound fr.code fr.tags)
    (h : jumpTo ctx fr st cost dest rest = .next next st') :
    Boundary fr.code next.pc ∧ next.pc < fr.code.size ∧ Bytes.getZ fr.code next.pc = 0x5b ∧
    next.pc = dest ∧ TagsJumpSound fr.code next.tags := by
  unfold jumpTo at h
  have ⟨hsound, hok_valid⟩ := arrive_sound (fl := fr.flags ctx.flags) (dest := dest) htags
  by_cases hok : (arrive (fr.flags ctx.flags) fr.code fr.tags dest).ok = true
  · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases h
    have ⟨hb, hlt, hop⟩ := hok_valid hok
    exact ⟨hb, hlt, hop, rfl, hsound⟩
  · have hokF : (arrive (fr.flags ctx.flags) fr.code fr.tags dest).ok = false := Bool.eq_false_iff.mpr hok
    simp only [hokF, Bool.not_false, ↓reduceIte, failWith] at h
    cases h

end Guillotine.Proofs
