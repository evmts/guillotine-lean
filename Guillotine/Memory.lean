import Guillotine.U256

namespace Guillotine.Memory

/-- In-bounds big-endian load. Lean erases the shared bound proof. -/
@[inline] private def readLimb (data : @& ByteArray) (off : Nat) (h : off + 8 ≤ data.size) : UInt64 :=
  ((data[off]'(by omega)).toUInt64 <<< 56) |||
  ((data[off + 1]'(by omega)).toUInt64 <<< 48) |||
  ((data[off + 2]'(by omega)).toUInt64 <<< 40) |||
  ((data[off + 3]'(by omega)).toUInt64 <<< 32) |||
  ((data[off + 4]'(by omega)).toUInt64 <<< 24) |||
  ((data[off + 5]'(by omega)).toUInt64 <<< 16) |||
  ((data[off + 6]'(by omega)).toUInt64 <<< 8) |||
  (data[off + 7]'(by omega)).toUInt64

private def paddedLimb (data : @& ByteArray) (off : Nat) : UInt64 := Id.run do
  if off >= data.size then return 0
  if h : off + 8 ≤ data.size then return readLimb data off h
  let n := data.size - off
  let mut word : UInt64 := 0
  for i in [:n] do
    word := (word <<< 8) ||| (data[off + i]!).toUInt64
  return word <<< ((8 - n).toUInt64 * 8)

/-- Read a 32-byte EVM word directly into its four stack limbs. Out-of-range
    bytes are zero. The full-width path performs a single bounds check. -/
def loadWord (data : @& ByteArray) (off : Nat) : U256 :=
  if h : off + 32 ≤ data.size then
    ⟨readLimb data (off+24) (by omega), readLimb data (off+16) (by omega),
     readLimb data (off+8) (by omega), readLimb data off (by omega)⟩
  else if off ≥ data.size then 0
  else ⟨paddedLimb data (off+24), paddedLimb data (off+16), paddedLimb data (off+8), paddedLimb data off⟩

/-- Eight big-endian bytes at `off`, zero past the end. -/
@[inline] def limbAt (data : @& ByteArray) (off : Nat) : UInt64 :=
  if h : off + 8 ≤ data.size then readLimb data off h else paddedLimb data off

/-- Inlined in-bounds load for the dispatch loop. -/
@[inline] def loadWordFast (data : @& ByteArray) (off : Nat) : U256 :=
  if h : off + 32 ≤ data.size then
    ⟨readLimb data (off+24) (by omega), readLimb data (off+16) (by omega),
     readLimb data (off+8) (by omega), readLimb data off (by omega)⟩
  else loadWord data off

/-- Byte `k` of a range-checked window, widened for limb assembly. -/
@[inline] private def ub (data : @& ByteArray) (off : USize) {w : Nat} (hw : w ≤ 1024)
    (h1 : off < 0x80000000) (h2 : off + USize.ofNat w ≤ data.usize) (k : Nat) (hk : k < w) : UInt64 :=
  (data.uget (off + USize.ofNat k) (window_lt hw h1 h2 k hk)).toUInt64

@[inline] private def limbU (data : @& ByteArray) (off : USize) {w : Nat} (hw : w ≤ 1024)
    (h1 : off < 0x80000000) (h2 : off + USize.ofNat w ≤ data.usize) (b : Nat) (hb : b + 8 ≤ w) : UInt64 :=
  (ub data off hw h1 h2 b (by omega) <<< 56) ||| (ub data off hw h1 h2 (b+1) (by omega) <<< 48) |||
  (ub data off hw h1 h2 (b+2) (by omega) <<< 40) ||| (ub data off hw h1 h2 (b+3) (by omega) <<< 32) |||
  (ub data off hw h1 h2 (b+4) (by omega) <<< 24) ||| (ub data off hw h1 h2 (b+5) (by omega) <<< 16) |||
  (ub data off hw h1 h2 (b+6) (by omega) <<< 8) ||| ub data off hw h1 h2 (b+7) (by omega)

/-- 32-byte load at a machine-word offset. One range check, no natural-number arithmetic. -/
@[inline] def loadWordU (data : @& ByteArray) (off : UInt64) : U256 :=
  let o := off.toUSize
  if h : o < 0x80000000 ∧ o + USize.ofNat 32 ≤ data.usize then
    ⟨limbU data o (by decide) h.1 h.2 24 (by decide), limbU data o (by decide) h.1 h.2 16 (by decide),
     limbU data o (by decide) h.1 h.2 8 (by decide), limbU data o (by decide) h.1 h.2 0 (by decide)⟩
  else loadWord data off.toNat

/-- Eight big-endian bytes that straddle the end of the array. -/
def tailLimb (data : @& ByteArray) (off : UInt64) : UInt64 :=
  ((byteAt data off).toUInt64 <<< 56) ||| ((byteAt data (off+1)).toUInt64 <<< 48) |||
  ((byteAt data (off+2)).toUInt64 <<< 40) ||| ((byteAt data (off+3)).toUInt64 <<< 32) |||
  ((byteAt data (off+4)).toUInt64 <<< 24) ||| ((byteAt data (off+5)).toUInt64 <<< 16) |||
  ((byteAt data (off+6)).toUInt64 <<< 8) ||| (byteAt data (off+7)).toUInt64

/-- Eight big-endian bytes at a machine-word offset, zero past the end. -/
@[inline] def limbAtU (data : @& ByteArray) (off : UInt64) : UInt64 :=
  let o := off.toUSize
  if h : o < 0x80000000 ∧ o + USize.ofNat 8 ≤ data.usize then
    limbU data o (by decide) h.1 h.2 0 (by decide)
  else tailLimb data off

/-- No machine offset truncation: huge CALLDATALOAD indices read zero. -/
@[inline] def loadCalldata (data : @& ByteArray) (off : U256) : U256 :=
  if off.fits64 then loadWord data off.l0.toNat else 0

/-- Gas and memory expansion have been checked by the opcode handler. -/
@[inline] private def writeLimb (mem : ByteArray) (off : Nat) (value : UInt64) : ByteArray :=
  let mem := mem.set! off ((value >>> 56).toUInt8)
  let mem := mem.set! (off + 1) ((value >>> 48).toUInt8)
  let mem := mem.set! (off + 2) ((value >>> 40).toUInt8)
  let mem := mem.set! (off + 3) ((value >>> 32).toUInt8)
  let mem := mem.set! (off + 4) ((value >>> 24).toUInt8)
  let mem := mem.set! (off + 5) ((value >>> 16).toUInt8)
  let mem := mem.set! (off + 6) ((value >>> 8).toUInt8)
  mem.set! (off + 7) value.toUInt8

def storeLimbs (mem : ByteArray) (off : Nat) (l0 l1 l2 l3 : UInt64) : ByteArray :=
  let mem := writeLimb mem off l3
  let mem := writeLimb mem (off+8) l2
  let mem := writeLimb mem (off+16) l1
  writeLimb mem (off+24) l0

@[inline] private def putLimb (mem : ByteArray) (off value : UInt64) : ByteArray :=
  let mem := setByte mem off (value >>> 56).toUInt8
  let mem := setByte mem (off+1) (value >>> 48).toUInt8
  let mem := setByte mem (off+2) (value >>> 40).toUInt8
  let mem := setByte mem (off+3) (value >>> 32).toUInt8
  let mem := setByte mem (off+4) (value >>> 24).toUInt8
  let mem := setByte mem (off+5) (value >>> 16).toUInt8
  let mem := setByte mem (off+6) (value >>> 8).toUInt8
  setByte mem (off+7) value.toUInt8

/-- 32-byte store at a machine-word offset the caller has range-checked. -/
def storeLimbsU (mem : ByteArray) (off l0 l1 l2 l3 : UInt64) : ByteArray :=
  putLimb (putLimb (putLimb (putLimb mem off l3) (off+8) l2) (off+16) l1) (off+24) l0

@[inline] def storeWord (mem : ByteArray) (off : Nat) (word : U256) : ByteArray :=
  storeLimbs mem off word.l0 word.l1 word.l2 word.l3

@[inline] def storeByte (mem : ByteArray) (off : Nat) (word : U256) : ByteArray :=
  mem.set! off word.l0.toUInt8

/-! ### Memory operation invariants -/

theorem loadWordFast_eq_loadWord (data : ByteArray) (off : Nat) :
    loadWordFast data off = loadWord data off := by
  unfold loadWordFast
  by_cases h : off + 32 ≤ data.size
  · simp only [loadWord, h, ↓reduceDIte]
  · simp only [h, ↓reduceDIte]

theorem loadCalldata_eq_zero_of_not_fits64 (data : ByteArray) (off : U256) (h : off.fits64 = false) :
    loadCalldata data off = 0 := by
  simp [loadCalldata, h]

private theorem size_byteArray_set! (a : ByteArray) (i : Nat) (v : UInt8) :
    (a.set! i v).size = a.size := by
  cases a
  simp [ByteArray.set!, ByteArray.size]

private theorem size_setByte (a : ByteArray) (i : UInt64) (v : UInt8) :
    (setByte a i v).size = a.size := by
  unfold setByte
  dsimp only
  split
  · cases a
    exact Array.size_uset _
  · rfl

private theorem size_writeLimb (mem : ByteArray) (off : Nat) (value : UInt64) :
    (writeLimb mem off value).size = mem.size := by
  simp only [writeLimb, size_byteArray_set!]

private theorem size_putLimb (mem : ByteArray) (off value : UInt64) :
    (putLimb mem off value).size = mem.size := by
  simp only [putLimb, size_setByte]

@[simp] theorem size_storeByte (mem : ByteArray) (off : Nat) (word : U256) :
    (storeByte mem off word).size = mem.size :=
  size_byteArray_set! mem off word.l0.toUInt8

@[simp] theorem size_storeLimbs (mem : ByteArray) (off : Nat) (l0 l1 l2 l3 : UInt64) :
    (storeLimbs mem off l0 l1 l2 l3).size = mem.size := by
  simp only [storeLimbs, size_writeLimb]

@[simp] theorem size_storeWord (mem : ByteArray) (off : Nat) (word : U256) :
    (storeWord mem off word).size = mem.size :=
  size_storeLimbs mem off word.l0 word.l1 word.l2 word.l3

@[simp] theorem size_storeLimbsU (mem : ByteArray) (off l0 l1 l2 l3 : UInt64) :
    (storeLimbsU mem off l0 l1 l2 l3).size = mem.size := by
  simp only [storeLimbsU, size_putLimb]

end Guillotine.Memory
