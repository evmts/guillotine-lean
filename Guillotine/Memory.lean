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

def storeWord (mem : ByteArray) (off : Nat) (word : U256) : ByteArray :=
  let mem := writeLimb mem off word.l3
  let mem := writeLimb mem (off+8) word.l2
  let mem := writeLimb mem (off+16) word.l1
  writeLimb mem (off+24) word.l0

@[inline] def storeByte (mem : ByteArray) (off : Nat) (word : U256) : ByteArray :=
  mem.set! off word.l0.toUInt8

end Guillotine.Memory
