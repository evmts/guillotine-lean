/- Ethereum Keccak-256. The 25 lanes are stored unboxed in one constructor.
   Coordinates are (x,y) and input lanes advance x first (Keccak-f[1600]). -/
import GuillotineSpec.Hex
import Guillotine.U256

namespace GuillotineSpec.Keccak

private def roundConstants : Array UInt64 := #[
  0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
  0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
  0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

private structure State where
  a00 : UInt64 := 0
  a10 : UInt64 := 0
  a20 : UInt64 := 0
  a30 : UInt64 := 0
  a40 : UInt64 := 0
  a01 : UInt64 := 0
  a11 : UInt64 := 0
  a21 : UInt64 := 0
  a31 : UInt64 := 0
  a41 : UInt64 := 0
  a02 : UInt64 := 0
  a12 : UInt64 := 0
  a22 : UInt64 := 0
  a32 : UInt64 := 0
  a42 : UInt64 := 0
  a03 : UInt64 := 0
  a13 : UInt64 := 0
  a23 : UInt64 := 0
  a33 : UInt64 := 0
  a43 : UInt64 := 0
  a04 : UInt64 := 0
  a14 : UInt64 := 0
  a24 : UInt64 := 0
  a34 : UInt64 := 0
  a44 : UInt64 := 0

@[inline] private def rot (v n : UInt64) : UInt64 :=
  (v <<< n) ||| (v >>> (64 - n))

/-- θ followed by the fixed ρ/π permutation and row-local χ. -/
private def round (a : State) (rc : UInt64) : State :=
  let c0 := a.a00 ^^^ a.a01 ^^^ a.a02 ^^^ a.a03 ^^^ a.a04
  let c1 := a.a10 ^^^ a.a11 ^^^ a.a12 ^^^ a.a13 ^^^ a.a14
  let c2 := a.a20 ^^^ a.a21 ^^^ a.a22 ^^^ a.a23 ^^^ a.a24
  let c3 := a.a30 ^^^ a.a31 ^^^ a.a32 ^^^ a.a33 ^^^ a.a34
  let c4 := a.a40 ^^^ a.a41 ^^^ a.a42 ^^^ a.a43 ^^^ a.a44
  let d0 := c4 ^^^ rot c1 1
  let d1 := c0 ^^^ rot c2 1
  let d2 := c1 ^^^ rot c3 1
  let d3 := c2 ^^^ rot c4 1
  let d4 := c3 ^^^ rot c0 1
  let b00 := a.a00 ^^^ d0
  let b02 := rot (a.a10 ^^^ d1) 1
  let b04 := rot (a.a20 ^^^ d2) 62
  let b01 := rot (a.a30 ^^^ d3) 28
  let b03 := rot (a.a40 ^^^ d4) 27
  let b13 := rot (a.a01 ^^^ d0) 36
  let b10 := rot (a.a11 ^^^ d1) 44
  let b12 := rot (a.a21 ^^^ d2) 6
  let b14 := rot (a.a31 ^^^ d3) 55
  let b11 := rot (a.a41 ^^^ d4) 20
  let b21 := rot (a.a02 ^^^ d0) 3
  let b23 := rot (a.a12 ^^^ d1) 10
  let b20 := rot (a.a22 ^^^ d2) 43
  let b22 := rot (a.a32 ^^^ d3) 25
  let b24 := rot (a.a42 ^^^ d4) 39
  let b34 := rot (a.a03 ^^^ d0) 41
  let b31 := rot (a.a13 ^^^ d1) 45
  let b33 := rot (a.a23 ^^^ d2) 15
  let b30 := rot (a.a33 ^^^ d3) 21
  let b32 := rot (a.a43 ^^^ d4) 8
  let b42 := rot (a.a04 ^^^ d0) 18
  let b44 := rot (a.a14 ^^^ d1) 2
  let b41 := rot (a.a24 ^^^ d2) 61
  let b43 := rot (a.a34 ^^^ d3) 56
  let b40 := rot (a.a44 ^^^ d4) 14
  {
    a00 := b00 ^^^ ((~~~b10) &&& b20) ^^^ rc
    a10 := b10 ^^^ ((~~~b20) &&& b30)
    a20 := b20 ^^^ ((~~~b30) &&& b40)
    a30 := b30 ^^^ ((~~~b40) &&& b00)
    a40 := b40 ^^^ ((~~~b00) &&& b10)
    a01 := b01 ^^^ ((~~~b11) &&& b21)
    a11 := b11 ^^^ ((~~~b21) &&& b31)
    a21 := b21 ^^^ ((~~~b31) &&& b41)
    a31 := b31 ^^^ ((~~~b41) &&& b01)
    a41 := b41 ^^^ ((~~~b01) &&& b11)
    a02 := b02 ^^^ ((~~~b12) &&& b22)
    a12 := b12 ^^^ ((~~~b22) &&& b32)
    a22 := b22 ^^^ ((~~~b32) &&& b42)
    a32 := b32 ^^^ ((~~~b42) &&& b02)
    a42 := b42 ^^^ ((~~~b02) &&& b12)
    a03 := b03 ^^^ ((~~~b13) &&& b23)
    a13 := b13 ^^^ ((~~~b23) &&& b33)
    a23 := b23 ^^^ ((~~~b33) &&& b43)
    a33 := b33 ^^^ ((~~~b43) &&& b03)
    a43 := b43 ^^^ ((~~~b03) &&& b13)
    a04 := b04 ^^^ ((~~~b14) &&& b24)
    a14 := b14 ^^^ ((~~~b24) &&& b34)
    a24 := b24 ^^^ ((~~~b34) &&& b44)
    a34 := b34 ^^^ ((~~~b44) &&& b04)
    a44 := b44 ^^^ ((~~~b04) &&& b14)
  }

private def permute (st : State) : State := roundConstants.foldl round st

/-- Read eight checked bytes as one little-endian lane. -/
private def word (data : @& Bytes) (off : Nat) (h : off + 7 < data.size) : UInt64 :=
  (data[off]'(by omega)).toUInt64 |||
  ((data[off + 1]'(by omega)).toUInt64 <<< 8) |||
  ((data[off + 2]'(by omega)).toUInt64 <<< 16) |||
  ((data[off + 3]'(by omega)).toUInt64 <<< 24) |||
  ((data[off + 4]'(by omega)).toUInt64 <<< 32) |||
  ((data[off + 5]'(by omega)).toUInt64 <<< 40) |||
  ((data[off + 6]'(by omega)).toUInt64 <<< 48) |||
  ((data[off + 7]'(by omega)).toUInt64 <<< 56)

private def paddedWord (data : @& Bytes) (off : Nat) : UInt64 :=
  if h : off + 7 < data.size then word data off h
  else if off > data.size then 0
  else Id.run do
    let n := data.size - off
    let mut lane : UInt64 := 1 <<< (8 * n.toUInt64)
    for i in [:n] do
      lane := lane ||| ((data[off + i]!).toUInt64 <<< (8 * i.toUInt64))
    return lane

private def absorb (s : State) (data : @& Bytes) (off : Nat) (final : Bool) : State :=
  {s with
    a00 := s.a00 ^^^ paddedWord data off
    a10 := s.a10 ^^^ paddedWord data (off + 8)
    a20 := s.a20 ^^^ paddedWord data (off + 16)
    a30 := s.a30 ^^^ paddedWord data (off + 24)
    a40 := s.a40 ^^^ paddedWord data (off + 32)
    a01 := s.a01 ^^^ paddedWord data (off + 40)
    a11 := s.a11 ^^^ paddedWord data (off + 48)
    a21 := s.a21 ^^^ paddedWord data (off + 56)
    a31 := s.a31 ^^^ paddedWord data (off + 64)
    a41 := s.a41 ^^^ paddedWord data (off + 72)
    a02 := s.a02 ^^^ paddedWord data (off + 80)
    a12 := s.a12 ^^^ paddedWord data (off + 88)
    a22 := s.a22 ^^^ paddedWord data (off + 96)
    a32 := s.a32 ^^^ paddedWord data (off + 104)
    a42 := s.a42 ^^^ paddedWord data (off + 112)
    a03 := s.a03 ^^^ paddedWord data (off + 120)
    a13 := s.a13 ^^^ paddedWord data (off + 128) ^^^ (if final then 0x8000000000000000 else 0)
  }

/-- Fixed-length ABI words use one block, with both padding bytes at known offsets. -/
private def fixed32 (data : @& Bytes) (h : data.size = 32) : State :=
  { a00 := word data 0 (by omega), a10 := word data 8 (by omega),
    a20 := word data 16 (by omega), a30 := word data 24 (by omega),
    a40 := 1, a13 := 0x8000000000000000 }

private def fixed64 (data : @& Bytes) (h : data.size = 64) : State :=
  { a00 := word data 0 (by omega), a10 := word data 8 (by omega),
    a20 := word data 16 (by omega), a30 := word data 24 (by omega),
    a40 := word data 32 (by omega), a01 := word data 40 (by omega),
    a11 := word data 48 (by omega), a21 := word data 56 (by omega),
    a31 := 1, a13 := 0x8000000000000000 }

private def emptyDigest : ByteArray := ⟨#[
  0xc5,0xd2,0x46,0x01,0x86,0xf7,0x23,0x3c,0x92,0x7e,0x7d,0xb2,0xdc,0xc7,0x03,0xc0,
  0xe5,0x00,0xb6,0x53,0xca,0x82,0x27,0x3b,0x7b,0xfa,0xd8,0x04,0x5d,0x85,0xa4,0x70]⟩

private def pushLane (out : ByteArray) (x : UInt64) : ByteArray := Id.run do
  let mut out := out
  for i in [:8] do out := out.push ((x >>> (8 * i.toUInt64)).toUInt8)
  return out

private def finalState (input : Bytes) : State := Id.run do
  if h : input.size = 32 then return permute (fixed32 input h)
  if h : input.size = 64 then return permute (fixed64 input h)
  let mut st := {}
  let blocks := input.size / 136
  for i in [:blocks] do
    st := permute (absorb st input (136 * i) false)
  return permute (absorb st input (136 * blocks) true)

def hash (input : Bytes) : Bytes :=
  if input.isEmpty then emptyDigest
  else
    let s := finalState input
    let out := pushLane (ByteArray.emptyWithCapacity 32) s.a00
    pushLane (pushLane (pushLane out s.a10) s.a20) s.a30

/-- The digest serializes little-endian lanes but an EVM stack word is big-endian. -/
@[inline] private def swapBytes (x : UInt64) : UInt64 :=
  let x := ((x &&& 0x00ff00ff00ff00ff) <<< 8) ||| ((x >>> 8) &&& 0x00ff00ff00ff00ff)
  let x := ((x &&& 0x0000ffff0000ffff) <<< 16) ||| ((x >>> 16) &&& 0x0000ffff0000ffff)
  (x <<< 32) ||| (x >>> 32)

def hashWord (input : Bytes) : Nat :=
  if input.isEmpty then 0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470
  else
    let st := finalState input
    let hi := (swapBytes st.a00).toNat <<< 64 ||| (swapBytes st.a10).toNat
    let lo := (swapBytes st.a20).toNat <<< 64 ||| (swapBytes st.a30).toNat
    hi <<< 128 ||| lo

/-- Digest as a stack word: limbs come straight from the byte-swapped lanes. -/
def hashU256 (input : Bytes) : Guillotine.U256 :=
  if input.isEmpty then
    ⟨0x7bfad8045d85a470, 0xe500b653ca82273b, 0x927e7db2dcc703c0, 0xc5d2460186f7233c⟩
  else
    let st := finalState input
    ⟨swapBytes st.a30, swapBytes st.a20, swapBytes st.a10, swapBytes st.a00⟩

end GuillotineSpec.Keccak
