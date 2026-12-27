import Guillotine.U256

namespace Guillotine

/-- EVM stack as unboxed 64-bit limbs. Word `i` occupies offsets `4*(i+1)` to
    `4*(i+1)+3`, least significant limb first. Offsets 0 to 3 are scratch, so the
    dispatch loop can spill or reload its cached top word without testing for an
    empty stack. `data` always has room for the slot at index `size`. -/
structure Stack where
  data : FloatArray
  size : Nat

namespace Stack

def empty : Stack := ⟨FloatArray.empty, 0⟩

instance : Inhabited Stack := ⟨empty⟩

@[noinline] def grow (d : FloatArray) (need : Nat) : FloatArray := Id.run do
  let mut d := d
  for _ in [d.size:max (need + 28) (2 * d.size)] do d := d.push (Float.ofBits 0)
  return d

@[inline] def ensure (d : FloatArray) (need : UInt64) : FloatArray :=
  if d.usize.toUInt64 < need then grow d need.toNat else d

@[inline] def rd (d : @& FloatArray) (i : UInt64) : UInt64 :=
  let j := i.toUSize
  if h : j < d.usize then (d.uget j (lt_of_lt_toUSize h)).toBits else 0

@[inline] def wr (d : FloatArray) (i v : UInt64) : FloatArray :=
  let j := i.toUSize
  if h : j < d.usize then d.uset j (Float.ofBits v) (lt_of_lt_toUSize h) else d

theorem size_uset (d : FloatArray) (i : USize) (v : Float) (h : i.toNat < d.size) :
    (d.uset i v h).size = d.size := by
  cases d
  exact Array.size_uset _

/-- Four limbs behind one range check. Out-of-range reads return zero. -/
@[inline] def readWord (d : @& FloatArray) (off : UInt64) : U256 :=
  let o := off.toUSize
  if h : o < 0x80000000 ∧ o + USize.ofNat 4 ≤ d.usize then
    ⟨(d.uget (o + USize.ofNat 0) (window_lt (by decide) h.1 h.2 0 (by decide))).toBits,
     (d.uget (o + USize.ofNat 1) (window_lt (by decide) h.1 h.2 1 (by decide))).toBits,
     (d.uget (o + USize.ofNat 2) (window_lt (by decide) h.1 h.2 2 (by decide))).toBits,
     (d.uget (o + USize.ofNat 3) (window_lt (by decide) h.1 h.2 3 (by decide))).toBits⟩
  else 0

/-- Four in-place limb writes behind one range check. Out-of-range writes are dropped. -/
@[inline] def writeWord (d : FloatArray) (off : UInt64) (w : U256) : FloatArray :=
  let o := off.toUSize
  if h : o < 0x80000000 ∧ o + USize.ofNat 4 ≤ d.usize then
    have p0 := window_lt (n := d.size) (by decide) h.1 h.2 0 (by decide)
    have p1 := window_lt (n := d.size) (by decide) h.1 h.2 1 (by decide)
    have p2 := window_lt (n := d.size) (by decide) h.1 h.2 2 (by decide)
    have p3 := window_lt (n := d.size) (by decide) h.1 h.2 3 (by decide)
    let d1 := d.uset (o + USize.ofNat 0) (Float.ofBits w.l0) p0
    let d2 := d1.uset (o + USize.ofNat 1) (Float.ofBits w.l1) (by rw [size_uset]; exact p1)
    let d3 := d2.uset (o + USize.ofNat 2) (Float.ofBits w.l2) (by rw [size_uset, size_uset]; exact p2)
    d3.uset (o + USize.ofNat 3) (Float.ofBits w.l3) (by rw [size_uset, size_uset, size_uset]; exact p3)
  else d

/-- Word `i` counted from the bottom. Absent words read as zero. -/
def get (s : Stack) (i : Nat) : U256 :=
  if i < s.size then readWord s.data (4*(i.toUInt64+1)) else 0

def push (s : Stack) (w : U256) : Stack :=
  let off := 4*(s.size.toUInt64+1)
  ⟨writeWord (ensure s.data (off+8)) off w, s.size+1⟩

def set (s : Stack) (i : Nat) (w : U256) : Stack :=
  if i < s.size then ⟨writeWord s.data (4*(i.toUInt64+1)) w, s.size⟩ else s

/-- Dropping words only lowers the size. The slab is retained. -/
def shrink (s : Stack) (n : Nat) : Stack := ⟨s.data, min n s.size⟩

def toArray (s : Stack) : Array U256 := (Array.range s.size).map s.get

@[simp] theorem size_push (s : Stack) (w : U256) : (s.push w).size = s.size + 1 := rfl

@[simp] theorem size_set (s : Stack) (i : Nat) (w : U256) : (s.set i w).size = s.size := by
  unfold set
  split <;> rfl

@[simp] theorem size_shrink (s : Stack) (n : Nat) : (s.shrink n).size = min n s.size := rfl

theorem size_shrink_le (s : Stack) (n : Nat) : (s.shrink n).size ≤ n := Nat.min_le_left _ _

theorem get_oob (s : Stack) (i : Nat) (h : s.size ≤ i) : s.get i = 0 := by
  unfold get
  simp only [Nat.not_lt_of_ge h, ↓reduceIte]

/-- A shrink hides all discarded words, even when their bits remain in the slab. -/
theorem get_shrink (s : Stack) (n i : Nat) :
    (s.shrink n).get i = if i < n then s.get i else 0 := by
  by_cases h : i < n
  · simp [get, shrink, Nat.lt_min, h]
  · simp [h, get_oob (s.shrink n) i (Nat.le_trans (size_shrink_le s n) (Nat.le_of_not_lt h))]

/-- The executable offset expression cannot wrap at any legal EVM stack index. -/
theorem slot_offset (i : Nat) (h : i < 1024) :
    (4 * (i.toUInt64 + 1)).toNat = 4 * (i + 1) := by
  simp only [Nat.toUInt64, UInt64.toNat_mul, UInt64.toNat_add, UInt64.toNat_ofNat',
    UInt64.reduceToNat, Nat.reducePow]
  omega

/-- The last limb of a lower slot lies strictly before the next occupied slot. -/
theorem slots_disjoint (i j : Nat) (hij : i < j) (hj : j < 1024) :
    (4 * (i.toUInt64 + 1)).toNat + 3 < (4 * (j.toUInt64 + 1)).toNat := by
  rw [slot_offset i (Nat.lt_trans hij hj), slot_offset j hj]
  omega

/-- A machine-size limb offset agrees with the unbounded slot arithmetic. -/
theorem limb_offset (i k : Nat) (hi : i < 1024) (hk : k < 4) :
    ((4 * (i.toUInt64 + 1)).toUSize + USize.ofNat k).toNat = 4 * (i + 1) + k := by
  have big : 4294967296 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have kv : (USize.ofNat k).toNat = k := USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (by omega) USize.le_size)
  have slot : 4 * (i + 1) < 2 ^ System.Platform.numBits := by omega
  rw [USize.toNat_add, UInt64.toNat_toUSize, slot_offset i hi, kv,
    Nat.mod_eq_of_lt slot, Nat.mod_eq_of_lt (by omega)]

/-- Updating one limb outside the read window leaves all four fields unchanged.
    No property of the floating-point representation is needed. -/
private theorem readWord_uset_ne {d : FloatArray} {i : USize} {v : Float}
    {hi : i.toNat < d.size} {off : UInt64}
    (apart : ∀ k : Nat, k < 4 → i.toNat ≠ (off.toUSize + USize.ofNat k).toNat) :
    readWord (d.uset i v hi) off = readWord d off := by
  have same : (d.uset i v hi).usize = d.usize := congrArg Nat.toUSize (size_uset d i v hi)
  have untouched (j : USize) (ne : i.toNat ≠ j.toNat)
      (h₁ : j.toNat < (d.uset i v hi).size) (h₂ : j.toNat < d.size) :
      (d.uset i v hi).uget j h₁ = d.uget j h₂ := by
    cases d
    exact Array.getElem_set_ne hi h₂ ne
  by_cases h : off.toUSize < 0x80000000 ∧ off.toUSize + USize.ofNat 4 ≤ d.usize
  · have h' : off.toUSize < 0x80000000 ∧ off.toUSize + USize.ofNat 4 ≤ (d.uset i v hi).usize := by
      rwa [same]
    simp only [readWord, dite_eq_left h', dite_eq_left h]
    congr 1
    · exact congrArg Float.toBits (untouched _ (apart 0 (by decide)) _ _)
    · exact congrArg Float.toBits (untouched _ (apart 1 (by decide)) _ _)
    · exact congrArg Float.toBits (untouched _ (apart 2 (by decide)) _ _)
    · exact congrArg Float.toBits (untouched _ (apart 3 (by decide)) _ _)
  · have h' : ¬(off.toUSize < 0x80000000 ∧ off.toUSize + USize.ofNat 4 ≤ (d.uset i v hi).usize) := by
      rwa [same]
    simp only [readWord, dite_eq_right h', dite_eq_right h]

/-- A full word write cannot change a disjoint read, even on a short slab. -/
theorem readWord_writeWord_ne (d : FloatArray) (dst src : UInt64) (w : U256)
    (apart : ∀ k : Nat, k < 4 → ∀ l : Nat, l < 4 →
      (dst.toUSize + USize.ofNat k).toNat ≠ (src.toUSize + USize.ofNat l).toNat) :
    readWord (writeWord d dst w) src = readWord d src := by
  unfold writeWord
  dsimp only
  split
  · rw [readWord_uset_ne (apart 3 (by decide)), readWord_uset_ne (apart 2 (by decide)),
      readWord_uset_ne (apart 1 (by decide)), readWord_uset_ne (apart 0 (by decide))]
  · rfl

/-- Replacing any slot of a legal-height stack preserves every other observable word. -/
theorem get_set_ne (s : Stack) (i j : Nat) (w : U256)
    (height : s.size ≤ 1024) (ne : i ≠ j) :
    (s.set i w).get j = s.get j := by
  by_cases hi : i < s.size
  · by_cases hj : j < s.size
    · simp only [set, ite_eq_left hi, get, ite_eq_left hj]
      apply readWord_writeWord_ne
      intro k hk l hl
      rw [limb_offset i k (by omega) hk, limb_offset j l (by omega) hl]
      omega
    · simp only [get, size_set, ite_eq_right hj]
  · simp only [set, ite_eq_right hi]

@[simp] theorem size_toArray (s : Stack) : s.toArray.size = s.size := by
  simp [toArray]

end Stack
end Guillotine
