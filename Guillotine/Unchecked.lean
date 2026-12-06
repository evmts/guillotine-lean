/-! Bounds facts that let the dispatch loop index scalar arrays with machine
    words. Each accessor performs one unsigned comparison against the array's
    size and hands the kernel-checked consequence to `uget` or `uset`. -/

namespace Guillotine

theorem toUSize_toNat_le (n : Nat) : n.toUSize.toNat ≤ n := by
  change (USize.ofNat n).toNat ≤ n
  rw [USize.toNat_ofNat']
  exact Nat.mod_le _ _

/-- An index below the machine-word size of an array is below its length. -/
theorem lt_of_lt_toUSize {n : Nat} {i : USize} (h : i < n.toUSize) : i.toNat < n :=
  Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) (toUSize_toNat_le n)

/-- One range check `off + w ≤ size` with `off < 2^31` covers every byte of the
    window, because none of the index additions can wrap. -/
theorem window_lt {n w : Nat} {off : USize} (hw : w ≤ 1024) (h1 : off < 0x80000000)
    (h2 : off + USize.ofNat w ≤ n.toUSize) (k : Nat) (hk : k < w) :
    (off + USize.ofNat k).toNat < n := by
  have a : off.toNat < 2147483648 := by
    have := USize.lt_iff_toNat_lt.mp h1
    rwa [show (0x80000000 : USize).toNat = 2147483648 from USize.toNat_ofNat_of_lt_32 (by decide)] at this
  have big : 4294967296 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have wv : (USize.ofNat w).toNat = w := USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (by omega) USize.le_size)
  have kv : (USize.ofNat k).toNat = k := USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (by omega) USize.le_size)
  have b := USize.le_iff_toNat_le.mp h2
  have le := toUSize_toNat_le n
  rw [USize.toNat_add, wv, Nat.mod_eq_of_lt (by omega)] at b
  rw [USize.toNat_add, kv, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Byte at a machine-word index, zero past the end. -/
@[inline] def byteAtU (a : @& ByteArray) (j : USize) : UInt8 :=
  if h : j < a.usize then a.uget j (lt_of_lt_toUSize h) else 0

@[inline] def byteAt (a : @& ByteArray) (i : UInt64) : UInt8 := byteAtU a i.toUSize

/-- In-place byte write at a machine-word index. Out-of-range writes are dropped. -/
@[inline] def setByte (a : ByteArray) (i : UInt64) (v : UInt8) : ByteArray :=
  let j := i.toUSize
  if h : j < a.usize then a.uset j v (lt_of_lt_toUSize h) else a

end Guillotine
