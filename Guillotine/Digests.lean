namespace Guillotine.Digests

@[inline] private def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))
@[inline] private def rotl (x n : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))

private def pushWord (buf : ByteArray) (x : UInt32) (big : Bool) : ByteArray := Id.run do
  let mut out := buf
  for i in [0:4] do
    let shift := 8 * (if big then 3 - i else i)
    out := out.push ((x >>> shift.toUInt32).toUInt8)
  return out

private def pad (bytes : ByteArray) (big : Bool) : ByteArray := Id.run do
  let mut padded := bytes.push 0x80
  for _ in [0:(55 + 64 - bytes.size % 64) % 64] do padded := padded.push 0
  let bits := bytes.size.toUInt64 * 8
  for i in [0:8] do
    let shift := 8 * (if big then 7 - i else i)
    padded := padded.push ((bits >>> shift.toUInt64).toUInt8)
  return padded

private def readBlock (data : ByteArray) (off : Nat) (big : Bool) : Array UInt32 := Id.run do
  let mut block := Array.emptyWithCapacity 64
  for i in [0:16] do
    let mut word : UInt32 := 0
    for j in [0:4] do
      let k := if big then j else 3 - j
      word := (word <<< 8) ||| (data[off + i * 4 + k]!).toUInt32
    block := block.push word
  return block

private def shaK : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- SHA-256 with FIPS 180-4 big-endian length and message schedule. -/
def sha256 (input : ByteArray) : ByteArray := Id.run do
  let data := pad input true
  let mut h : Array UInt32 := #[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19]
  for b in [0:data.size / 64] do
    let mut w := readBlock data (b * 64) true
    for i in [16:64] do
      let x := w[i - 15]!
      let y := w[i - 2]!
      let s0 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
      let s1 := rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10)
      w := w.push (w[i - 16]! + s0 + w[i - 7]! + s1)
    let mut a := h[0]!
    let mut b := h[1]!
    let mut c := h[2]!
    let mut d := h[3]!
    let mut e := h[4]!
    let mut f := h[5]!
    let mut g := h[6]!
    let mut z := h[7]!
    for i in [0:64] do
      let s0 := rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22
      let s1 := rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25
      let t1 := z + s1 + ((e &&& f) ^^^ ((~~~e) &&& g)) + shaK[i]! + w[i]!
      let t2 := s0 + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
      z := g
      g := f
      f := e
      e := d + t1
      d := c
      c := b
      b := a
      a := t1 + t2
    h := Array.zipWith (· + ·) h #[a,b,c,d,e,f,g,z]
  return h.foldl (fun acc x => pushWord acc x true) ByteArray.empty

private def leftSchedule : Array Nat := #[
  0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,
  7,4,13,1,10,6,15,3,12,0,9,5,2,14,11,8,
  3,10,14,4,9,15,8,1,2,7,0,6,13,11,5,12,
  1,9,11,10,0,8,12,4,13,3,7,15,14,5,6,2,
  4,0,5,9,7,12,2,10,14,1,3,8,11,6,15,13]
private def rightSchedule : Array Nat := #[
  5,14,7,0,9,2,11,4,13,6,15,8,1,10,3,12,
  6,11,3,7,0,13,5,10,14,15,8,12,4,9,1,2,
  15,5,1,3,7,14,6,9,11,8,12,2,10,0,4,13,
  8,6,4,1,3,11,15,0,5,12,2,13,9,7,10,14,
  12,15,10,4,1,5,8,7,6,2,13,14,0,3,9,11]
private def leftShift : Array UInt32 := #[
  11,14,15,12,5,8,7,9,11,13,14,15,6,7,9,8,
  7,6,8,13,11,9,7,15,7,12,15,9,11,7,13,12,
  11,13,6,7,14,9,13,15,14,8,13,6,5,12,7,5,
  11,12,14,15,14,15,9,8,9,14,5,6,8,6,5,12,
  9,15,5,11,6,8,13,12,5,12,13,14,11,8,5,6]
private def rightShift : Array UInt32 := #[
  8,9,9,11,13,15,15,5,7,7,8,11,14,14,12,6,
  9,13,15,7,12,8,9,11,7,7,12,7,6,15,13,11,
  9,7,15,11,8,6,6,14,12,13,5,14,13,13,7,5,
  15,5,8,11,14,14,6,14,6,9,12,9,12,5,15,8,
  8,5,12,9,12,5,14,6,8,13,6,5,15,13,11,11]

private def mix (round : Nat) (x y z : UInt32) : UInt32 :=
  match round with
  | 0 => x ^^^ y ^^^ z
  | 1 => (x &&& y) ||| ((~~~x) &&& z)
  | 2 => (x ||| (~~~y)) ^^^ z
  | 3 => (x &&& z) ||| (y &&& (~~~z))
  | _ => x ^^^ (y ||| (~~~z))

private def ripemdLine (right : Bool) (h w : Array UInt32) : Array UInt32 := Id.run do
  let ks : Array UInt32 := if right then #[0x50a28be6,0x5c4dd124,0x6d703ef3,0x7a6d76e9,0]
                            else #[0,0x5a827999,0x6ed9eba1,0x8f1bbcdc,0xa953fd4e]
  let shift := if right then rightShift else leftShift
  let sched := if right then rightSchedule else leftSchedule
  let mut a := h[0]!
  let mut b := h[1]!
  let mut c := h[2]!
  let mut d := h[3]!
  let mut e := h[4]!
  for i in [0:80] do
    let r := i / 16
    let f := mix (if right then 4 - r else r) b c d
    let t := rotl (a + f + w[sched[i]!]! + ks[r]!) shift[i]! + e
    a := e
    e := d
    d := rotl c 10
    c := b
    b := t
  return #[a,b,c,d,e]

/-- RIPEMD-160 with parallel left and right compression lines. -/
def ripemd160 (input : ByteArray) : ByteArray := Id.run do
  let data := pad input false
  let mut h : Array UInt32 := #[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0]
  for i in [0:data.size / 64] do
    let w := readBlock data (i * 64) false
    let l := ripemdLine false h w
    let r := ripemdLine true h w
    h := #[h[1]! + l[2]! + r[3]!, h[2]! + l[3]! + r[4]!, h[3]! + l[4]! + r[0]!,
           h[4]! + l[0]! + r[1]!, h[0]! + l[1]! + r[2]!]
  return h.foldl (fun acc x => pushWord acc x false) ByteArray.empty

end Guillotine.Digests
