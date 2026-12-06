import Std
import Guillotine.Unchecked

namespace Guillotine

/-- Least significant limb first. Lean stores all four fields as native UInt64s. -/
structure U256 where
  l0 : UInt64
  l1 : UInt64
  l2 : UInt64
  l3 : UInt64
  deriving BEq, DecidableEq, Repr, Inhabited

namespace U256

abbrev radix : Nat := 2 ^ 64
abbrev modulus : Nat := 2 ^ 256

@[inline] def small (x : UInt64) : U256 := ⟨x, 0, 0, 0⟩
@[inline] def ofNat (n : Nat) : U256 :=
  if n < radix then small n.toUInt64 else
    ⟨n.toUInt64, (n >>> 64).toUInt64, (n >>> 128).toUInt64, (n >>> 192).toUInt64⟩

instance (n : Nat) : OfNat U256 n := ⟨ofNat n⟩

@[inline] def toNat (x : U256) : Nat :=
  if x.l1 == 0 && x.l2 == 0 && x.l3 == 0 then x.l0.toNat
  else x.l0.toNat + radix * (x.l1.toNat + radix * (x.l2.toNat + radix * x.l3.toNat))

@[inline] def fits64 (x : U256) : Bool := (x.l1 ||| x.l2 ||| x.l3) == 0
@[inline] def isZero (x : U256) : Bool := (x.l0 ||| x.l1 ||| x.l2 ||| x.l3) == 0
@[inline] def isNeg (x : U256) : Bool := x.l3 >= 0x8000000000000000

@[inline] def ult (x y : U256) : Bool :=
  if x.l3 != y.l3 then x.l3 < y.l3 else if x.l2 != y.l2 then x.l2 < y.l2
  else if x.l1 != y.l1 then x.l1 < y.l1 else x.l0 < y.l0

@[inline] def eq (x y : U256) : Bool :=
  x.l0 == y.l0 && x.l1 == y.l1 && x.l2 == y.l2 && x.l3 == y.l3

@[inline] def ofBool (b : Bool) : U256 := small (if b then 1 else 0)

@[inline] private def bit (c : Bool) : UInt64 := if c then 1 else 0

/-- Carry out of a three-input limb addition. Equality handles a carry into an all-ones sum. -/
@[inline] private def carry (a b : UInt64) (c : Bool) : Bool :=
  if c then a + b + 1 ≤ a else a + b < a

@[inline] def add (x y : U256) : U256 :=
  let c0 := carry x.l0 y.l0 false
  let c1 := carry x.l1 y.l1 c0
  let c2 := carry x.l2 y.l2 c1
  ⟨x.l0 + y.l0, x.l1 + y.l1 + bit c0, x.l2 + y.l2 + bit c1, x.l3 + y.l3 + bit c2⟩

@[inline] private def borrow (a b : UInt64) (c : Bool) : Bool :=
  if c then a ≤ b else a < b

@[inline] def sub (x y : U256) : U256 :=
  let b0 := borrow x.l0 y.l0 false
  let b1 := borrow x.l1 y.l1 b0
  let b2 := borrow x.l2 y.l2 b1
  ⟨x.l0 - y.l0, x.l1 - y.l1 - bit b0, x.l2 - y.l2 - bit b1, x.l3 - y.l3 - bit b2⟩

@[inline] def neg (x : U256) : U256 := sub 0 x
@[inline] def abs (x : U256) : U256 := if x.isNeg then x.neg else x

@[inline] def band (x y : U256) : U256 := ⟨x.l0 &&& y.l0, x.l1 &&& y.l1, x.l2 &&& y.l2, x.l3 &&& y.l3⟩
@[inline] def bor  (x y : U256) : U256 := ⟨x.l0 ||| y.l0, x.l1 ||| y.l1, x.l2 ||| y.l2, x.l3 ||| y.l3⟩
@[inline] def bxor (x y : U256) : U256 := ⟨x.l0 ^^^ y.l0, x.l1 ^^^ y.l1, x.l2 ^^^ y.l2, x.l3 ^^^ y.l3⟩
@[inline] def bnot (x : U256) : U256 := ⟨~~~x.l0, ~~~x.l1, ~~~x.l2, ~~~x.l3⟩

/-- Upper 64 bits of a full unsigned 64 × 64 multiplication. -/
@[inline] private def mulHigh (a b : UInt64) : UInt64 :=
  let al := a &&& 0xffffffff
  let bl := b &&& 0xffffffff
  let ah := a >>> 32
  let bh := b >>> 32
  let cross := ah * bl + ((al * bl) >>> 32)
  ah * bh + (cross >>> 32) + (((cross &&& 0xffffffff) + al * bh) >>> 32)

@[inline] private def mulLimb (x : U256) (a : UInt64) : U256 :=
  let p1 := x.l1 * a
  let p2 := x.l2 * a
  let l1 := p1 + mulHigh x.l0 a
  let l2 := p2 + (mulHigh x.l1 a + bit (l1 < p1))
  ⟨x.l0 * a, l1, l2, x.l3 * a + mulHigh x.l2 a + bit (l2 < p2)⟩

/-- Full four-limb product without case analysis on operand width. -/
@[inline] def mulWide (x y : U256) : U256 :=
  let r0 := mulLimb x y.l0
  let r1 := mulLimb ⟨0, x.l0, x.l1, x.l2⟩ y.l1
  let r2 := mulLimb ⟨0, 0, x.l0, x.l1⟩ y.l2
  add (add r0 r1) (add r2 ⟨0, 0, 0, x.l0 * y.l3⟩)

/-- Low and high halves of a 64 × 64 product. -/
@[inline] def mulLo (a b : UInt64) : UInt64 := a * b
@[inline] def mulHi (a b : UInt64) : UInt64 := mulHigh a b

@[inline] def mul (x y : U256) : U256 :=
  if x.fits64 && y.fits64 then ⟨x.l0 * y.l0, mulHigh x.l0 y.l0, 0, 0⟩
  else if y.fits64 then mulLimb x y.l0
  else if x.fits64 then mulLimb y x.l0
  else
    let r0 := mulLimb x y.l0
    let r1 := mulLimb ⟨0, x.l0, x.l1, x.l2⟩ y.l1
    let r2 := mulLimb ⟨0, 0, x.l0, x.l1⟩ y.l2
    add (add r0 r1) (add r2 ⟨0, 0, 0, x.l0 * y.l3⟩)

/- Shifts select every result limb with scalar conditionals. A structure never
   flows through a branch, so inlined callers keep all four limbs in registers. -/

@[inline] private def sel4 (w a b c d : UInt64) : UInt64 :=
  if w == 0 then a else if w == 1 then b else if w == 2 then c else d

@[inline] private def left (x : U256) (k : UInt64) : U256 :=
  let t := k &&& 63
  let w := k >>> 6
  let a0 := sel4 w x.l0 0 0 0
  let a1 := sel4 w x.l1 x.l0 0 0
  let a2 := sel4 w x.l2 x.l1 x.l0 0
  let a3 := sel4 w x.l3 x.l2 x.l1 x.l0
  let u := 64 - t
  ⟨a0 <<< t,
   if t == 0 then a1 else (a1 <<< t) ||| (a0 >>> u),
   if t == 0 then a2 else (a2 <<< t) ||| (a1 >>> u),
   if t == 0 then a3 else (a3 <<< t) ||| (a2 >>> u)⟩

@[inline] private def right (x : U256) (k : UInt64) : U256 :=
  let t := k &&& 63
  let w := k >>> 6
  let a0 := sel4 w x.l0 x.l1 x.l2 x.l3
  let a1 := sel4 w x.l1 x.l2 x.l3 0
  let a2 := sel4 w x.l2 x.l3 0 0
  let a3 := sel4 w x.l3 0 0 0
  let u := 64 - t
  ⟨if t == 0 then a0 else (a0 >>> t) ||| (a1 <<< u),
   if t == 0 then a1 else (a1 >>> t) ||| (a2 <<< u),
   if t == 0 then a2 else (a2 >>> t) ||| (a3 <<< u),
   a3 >>> t⟩

@[inline] private def inRange (s : U256) (bound : UInt64) : Bool := s.fits64 && s.l0 < bound

@[inline] private def keep (c : Bool) (v : UInt64) : UInt64 := if c then v else 0

@[inline] def shl (s x : U256) : U256 :=
  let ok := inRange s 256
  let r := left x (s.l0 &&& 255)
  ⟨keep ok r.l0, keep ok r.l1, keep ok r.l2, keep ok r.l3⟩

@[inline] def shr (s x : U256) : U256 :=
  let ok := inRange s 256
  let r := right x (s.l0 &&& 255)
  ⟨keep ok r.l0, keep ok r.l1, keep ok r.l2, keep ok r.l3⟩

/-- Arithmetic shift as a logical shift of the complement for negative words. -/
@[inline] def sar (s x : U256) : U256 :=
  let m : UInt64 := if x.isNeg then ~~~0 else 0
  let r := shr s ⟨x.l0 ^^^ m, x.l1 ^^^ m, x.l2 ^^^ m, x.l3 ^^^ m⟩
  ⟨r.l0 ^^^ m, r.l1 ^^^ m, r.l2 ^^^ m, r.l3 ^^^ m⟩

@[inline] def byte (i x : U256) : U256 :=
  let ok := inRange i 32
  small (keep ok ((right x ((31 - (i.l0 &&& 31)) * 8)).l0 &&& 255))

@[inline] def signextend (i x : U256) : U256 :=
  let ok := inRange i 31
  let shift := (31 - (i.l0 &&& 31)) * 8
  let r := sar (small shift) (left x shift)
  ⟨if ok then r.l0 else x.l0, if ok then r.l1 else x.l1, if ok then r.l2 else x.l2, if ok then r.l3 else x.l3⟩

@[inline] def clz64 (x : U256) : UInt64 :=
  if x.l3 != 0 then 63 - x.l3.log2 else if x.l2 != 0 then 127 - x.l2.log2
  else if x.l1 != 0 then 191 - x.l1.log2 else if x.l0 != 0 then 255 - x.l0.log2 else 256

private def divideLoop : Nat → U256 → U256 → U256 → U256 × U256
  | 0, _, q, r => (q, r)
  | n+1, d, q, r =>
    let take := !(ult r d)
    let q' := left q 1
    divideLoop n (right d 1) {q' with l0 := q'.l0 ||| bit take} (if take then sub r d else r)

/-- Divide two radix-2^32 digits using the incoming remainder. For a nonzero
    32-bit divisor both partial dividends fit in a single machine register. -/
@[inline] private def divLimb32 (x r d : UInt64) : UInt64 × UInt64 :=
  let high := (r <<< 32) ||| (x >>> 32)
  let low := ((high % d) <<< 32) ||| (x &&& 0xffffffff)
  (((high / d) <<< 32) ||| (low / d), low % d)

private def divSmall (x : U256) (d : UInt64) : U256 × U256 :=
  let (q3,r3) := divLimb32 x.l3 0 d
  let (q2,r2) := divLimb32 x.l2 r3 d
  let (q1,r1) := divLimb32 x.l1 r2 d
  let (q0,r0) := divLimb32 x.l0 r1 d
  (⟨q0,q1,q2,q3⟩, small r0)

def divRem (x y : U256) : U256 × U256 :=
  if y.isZero then (0, 0)
  else if x.fits64 && y.fits64 then (small (x.l0 / y.l0), small (x.l0 % y.l0))
  else if y == 1 then (x, 0)
  else if y.fits64 && y.l0 ≤ 0xffffffff then divSmall x y.l0
  else if ult x y then (0, x)
  else
    let k := clz64 y - clz64 x
    divideLoop (k.toNat+1) (left y k) 0 x

def udiv (x y : U256) : U256 := (divRem x y).1
def umod (x y : U256) : U256 := (divRem x y).2

def sdiv (x y : U256) : U256 :=
  let q := udiv x.abs y.abs
  if x.isNeg != y.isNeg then q.neg else q

def smod (x y : U256) : U256 :=
  let r := umod x.abs y.abs
  if x.isNeg then r.neg else r

/-- Inputs are below the nonzero modulus. Subtracting the gap avoids a 257-bit sum. -/
@[inline] private def addReduced (x y n : U256) : U256 :=
  let gap := sub n y
  if ult x gap then add x y else sub x gap

def addmod (x y n : U256) : U256 :=
  if n.isZero then 0 else addReduced (umod x n) (umod y n) n

private def mulModLoop (n : U256) : Nat → U256 → U256 → U256 → U256
  | 0, _, _, acc => acc
  | k+1, a, b, acc =>
    let acc' := if (b.l0 &&& 1) == 1 then addReduced acc a n else acc
    mulModLoop n k (addReduced a a n) (right b 1) acc'

def mulmod (x y n : U256) : U256 :=
  if n.isZero then 0
  else if clz64 x + clz64 y >= 256 then umod (mul x y) n
  else mulModLoop n (256 - (clz64 y).toNat) (umod x n) y 0

private def powLoop : Nat → U256 → U256 → U256 → U256
  | 0, _, _, acc => acc
  | k+1, b, e, acc =>
    let acc' := if (e.l0 &&& 1) == 1 then mul acc b else acc
    powLoop k (mul b b) (right e 1) acc'

def exp (b e : U256) : U256 := powLoop (256 - (clz64 e).toNat) b e 1

@[inline] def slt (x y : U256) : Bool := if x.isNeg != y.isNeg then x.isNeg else ult x y

def unary? : Nat → Option (U256 → U256)
  | 0x15 => some (fun a => ofBool a.isZero)
  | 0x19 => some bnot
  | 0x1e => some (fun a => small (clz64 a))
  | _ => none

def binary? : Nat → Option (U256 → U256 → U256)
  | 0x01 => some add
  | 0x02 => some mul
  | 0x03 => some sub
  | 0x04 => some udiv
  | 0x05 => some sdiv
  | 0x06 => some umod
  | 0x07 => some smod
  | 0x0a => some exp
  | 0x0b => some signextend
  | 0x10 => some (fun x y => ofBool (ult x y))
  | 0x11 => some (fun x y => ofBool (ult y x))
  | 0x12 => some (fun x y => ofBool (slt x y))
  | 0x13 => some (fun x y => ofBool (slt y x))
  | 0x14 => some (fun x y => ofBool (x == y))
  | 0x16 => some band
  | 0x17 => some bor
  | 0x18 => some bxor
  | 0x1a => some byte
  | 0x1b => some shl
  | 0x1c => some shr
  | 0x1d => some sar
  | _ => none

def ternary? : Nat → Option (U256 → U256 → U256 → U256)
  | 0x08 => some addmod
  | 0x09 => some mulmod
  | _ => none

private theorem toNat_eq_limbs (x : U256) : x.toNat =
    x.l0.toNat + radix * (x.l1.toNat + radix * (x.l2.toNat + radix * x.l3.toNat)) := by
  unfold toNat
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1.1, h.1.2, h.2]
  · rfl

theorem toNat_lt (x : U256) : x.toNat < modulus := by
  have h0 := x.l0.toNat_lt
  have h1 := x.l1.toNat_lt
  have h2 := x.l2.toNat_lt
  have h3 := x.l3.toNat_lt
  simp only [toNat_eq_limbs, modulus, radix, Nat.reducePow] at *
  omega

theorem toNat_ofNat (n : Nat) : (ofNat n).toNat = n % modulus := by
  rw [toNat_eq_limbs]
  unfold ofNat
  split
  · rename_i h
    simp only [small, Nat.toUInt64, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.mul_zero, Nat.add_zero,
      modulus, radix, Nat.reducePow] at *
    omega
  · simp only [Nat.toUInt64, UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow, modulus, radix, Nat.reducePow]
    omega

private theorem carry_spec (a b : UInt64) (c : Bool) :
    (a+b+bit c).toNat + radix * (bit (carry a b c)).toNat = a.toNat+b.toNat+(bit c).toNat := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  cases c <;> simp only [carry, bit, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
    UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_add,
    UInt64.reduceToNat, radix, Nat.reducePow] at * <;> split <;> simp <;> omega

/-- The runtime's three carry propagations implement addition modulo 2^256. -/
theorem toNat_add (x y : U256) : (add x y).toNat = (x.toNat + y.toNat) % modulus := by
  let c0 := carry x.l0 y.l0 false
  let c1 := carry x.l1 y.l1 c0
  let c2 := carry x.l2 y.l2 c1
  have h0 := carry_spec x.l0 y.l0 false
  have h1 := carry_spec x.l1 y.l1 c0
  have h2 := carry_spec x.l2 y.l2 c1
  have h3 := carry_spec x.l3 y.l3 c2
  have bounds := toNat_lt (add x y)
  simp only [bit, Bool.false_eq_true, ↓reduceIte, UInt64.add_zero, UInt64.reduceToNat, Nat.add_zero] at h0
  change (x.l0 + y.l0).toNat + radix * (bit c0).toNat = _ at h0
  simp only [toNat_eq_limbs, add, ←show carry x.l0 y.l0 false = c0 from rfl,
    ←show carry x.l1 y.l1 c0 = c1 from rfl,
    ←show carry x.l2 y.l2 c1 = c2 from rfl, modulus, radix, Nat.reducePow] at *
  omega

private theorem borrow_spec (a b : UInt64) (c : Bool) :
    (a-b-bit c).toNat + b.toNat + (bit c).toNat = a.toNat + radix * (bit (borrow a b c)).toNat := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  cases c <;> simp only [borrow, bit, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
    UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub,
    UInt64.reduceToNat, radix, Nat.reducePow] at * <;> split <;> simp <;> omega

theorem toNat_sub (x y : U256) : (sub x y).toNat = (x.toNat + modulus - y.toNat) % modulus := by
  let b0 := borrow x.l0 y.l0 false
  let b1 := borrow x.l1 y.l1 b0
  let b2 := borrow x.l2 y.l2 b1
  have h0 := borrow_spec x.l0 y.l0 false
  have h1 := borrow_spec x.l1 y.l1 b0
  have h2 := borrow_spec x.l2 y.l2 b1
  have h3 := borrow_spec x.l3 y.l3 b2
  have bounds := toNat_lt (sub x y)
  have hy := toNat_lt y
  simp only [bit, Bool.false_eq_true, ↓reduceIte, UInt64.sub_zero, UInt64.reduceToNat, Nat.add_zero] at h0
  change (x.l0 - y.l0).toNat + y.l0.toNat = x.l0.toNat + radix * (bit b0).toNat at h0
  simp only [toNat_eq_limbs, sub, ←show borrow x.l0 y.l0 false = b0 from rfl,
    ←show borrow x.l1 y.l1 b0 = b1 from rfl,
    ←show borrow x.l2 y.l2 b1 = b2 from rfl, modulus, radix, Nat.reducePow] at *
  omega

end U256
end Guillotine
