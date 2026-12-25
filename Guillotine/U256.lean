-- `Init` suffices. `import Std` would link the whole library into programs that need none of it.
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

/-! ### Extensionality, comparisons, bitwise operations, and multiplication proofs -/

@[ext] theorem ext {x y : U256}
    (h0 : x.l0 = y.l0) (h1 : x.l1 = y.l1) (h2 : x.l2 = y.l2) (h3 : x.l3 = y.l3) : x = y := by
  cases x
  cases y
  cases h0
  cases h1
  cases h2
  cases h3
  rfl

@[simp] theorem toNat_small (x : UInt64) : (small x).toNat = x.toNat := by
  simp [toNat_eq_limbs, small]

@[simp] theorem toNat_zero : (0 : U256).toNat = 0 := by
  decide

@[simp] theorem toNat_ofBool (b : Bool) : (ofBool b).toNat = if b then 1 else 0 := by
  cases b <;> decide

/-- Two 4-limb words with the same natural value are identical. -/
theorem eq_of_toNat_eq {x y : U256} (h : x.toNat = y.toNat) : x = y := by
  have hx0 := x.l0.toNat_lt; have hx1 := x.l1.toNat_lt
  have hx2 := x.l2.toNat_lt; have hx3 := x.l3.toNat_lt
  have hy0 := y.l0.toNat_lt; have hy1 := y.l1.toNat_lt
  have hy2 := y.l2.toNat_lt; have hy3 := y.l3.toNat_lt
  simp only [toNat_eq_limbs, radix, Nat.reducePow] at h
  ext
  · exact UInt64.toNat_inj.mp (by omega)
  · exact UInt64.toNat_inj.mp (by omega)
  · exact UInt64.toNat_inj.mp (by omega)
  · exact UInt64.toNat_inj.mp (by omega)

theorem ofNat_toNat (x : U256) : ofNat x.toNat = x := by
  apply eq_of_toNat_eq
  rw [toNat_ofNat, Nat.mod_eq_of_lt (toNat_lt x)]

private theorem ui64_or_eq_zero {a b : UInt64} : (a ||| b) = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    constructor
    · apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hb := congrArg (fun u : UInt64 => u.toBitVec.getLsbD i) h
      simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.toBitVec_zero,
        BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hb ⊢
      exact hb.1
    · apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hb := congrArg (fun u : UInt64 => u.toBitVec.getLsbD i) h
      simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.toBitVec_zero,
        BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hb ⊢
      exact hb.2
  · rintro ⟨rfl, rfl⟩
    rfl

theorem fits64_iff (x : U256) : x.fits64 = true ↔ x.toNat < radix := by
  have h0 := x.l0.toNat_lt; have h1 := x.l1.toNat_lt
  have h2 := x.l2.toNat_lt; have h3 := x.l3.toNat_lt
  have hz : (0 : UInt64).toNat = 0 := rfl
  simp only [fits64, beq_iff_eq, ui64_or_eq_zero, toNat_eq_limbs, radix, Nat.reducePow]
  constructor
  · rintro ⟨⟨h1z, h2z⟩, h3z⟩
    simp only [h1z, h2z, h3z, hz]
    omega
  · intro hlt
    exact ⟨⟨UInt64.toNat_inj.mp (by omega), UInt64.toNat_inj.mp (by omega)⟩,
      UInt64.toNat_inj.mp (by omega)⟩

theorem isZero_iff (x : U256) : x.isZero = true ↔ x.toNat = 0 := by
  have h0 := x.l0.toNat_lt; have h1 := x.l1.toNat_lt
  have h2 := x.l2.toNat_lt; have h3 := x.l3.toNat_lt
  have hz : (0 : UInt64).toNat = 0 := rfl
  simp only [isZero, beq_iff_eq, ui64_or_eq_zero, toNat_eq_limbs, radix, Nat.reducePow]
  constructor
  · rintro ⟨⟨⟨h0z, h1z⟩, h2z⟩, h3z⟩
    simp only [h0z, h1z, h2z, h3z, hz]
  · intro hzero
    exact ⟨⟨⟨UInt64.toNat_inj.mp (by omega), UInt64.toNat_inj.mp (by omega)⟩,
      UInt64.toNat_inj.mp (by omega)⟩, UInt64.toNat_inj.mp (by omega)⟩

theorem isZero_eq_true_iff (x : U256) : x.isZero = true ↔ x = 0 := by
  rw [isZero_iff]
  constructor
  · intro h
    exact eq_of_toNat_eq (by rw [h, toNat_zero])
  · rintro rfl
    exact toNat_zero

theorem eq_iff (x y : U256) : U256.eq x y = true ↔ x = y := by
  simp only [U256.eq, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    exact ext h0 h1 h2 h3
  · rintro rfl
    exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩

theorem ult_iff (x y : U256) : U256.ult x y = true ↔ x.toNat < y.toNat := by
  have hx0 := x.l0.toNat_lt; have hx1 := x.l1.toNat_lt
  have hx2 := x.l2.toNat_lt; have hx3 := x.l3.toNat_lt
  have hy0 := y.l0.toNat_lt; have hy1 := y.l1.toNat_lt
  have hy2 := y.l2.toNat_lt; have hy3 := y.l3.toNat_lt
  unfold ult
  simp only [toNat_eq_limbs, radix, Nat.reducePow]
  by_cases h3 : x.l3 ≠ y.l3
  · have h3n : x.l3.toNat ≠ y.l3.toNat := fun h => h3 (UInt64.toNat_inj.mp h)
    have h3b : (x.l3 != y.l3) = true := bne_iff_ne.mpr h3
    simp only [h3b, ↓reduceIte, decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
    omega
  · have h3eq : x.l3 = y.l3 := Classical.not_not.mp h3
    have h3n : x.l3.toNat = y.l3.toNat := congrArg UInt64.toNat h3eq
    have h3b : (x.l3 != y.l3) = false := bne_eq_false_iff_eq.mpr h3eq
    simp only [h3b, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : x.l2 ≠ y.l2
    · have h2n : x.l2.toNat ≠ y.l2.toNat := fun h => h2 (UInt64.toNat_inj.mp h)
      have h2b : (x.l2 != y.l2) = true := bne_iff_ne.mpr h2
      simp only [h2b, ↓reduceIte, decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
      omega
    · have h2eq : x.l2 = y.l2 := Classical.not_not.mp h2
      have h2n : x.l2.toNat = y.l2.toNat := congrArg UInt64.toNat h2eq
      have h2b : (x.l2 != y.l2) = false := bne_eq_false_iff_eq.mpr h2eq
      simp only [h2b, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : x.l1 ≠ y.l1
      · have h1n : x.l1.toNat ≠ y.l1.toNat := fun h => h1 (UInt64.toNat_inj.mp h)
        have h1b : (x.l1 != y.l1) = true := bne_iff_ne.mpr h1
        simp only [h1b, ↓reduceIte, decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
        omega
      · have h1eq : x.l1 = y.l1 := Classical.not_not.mp h1
        have h1n : x.l1.toNat = y.l1.toNat := congrArg UInt64.toNat h1eq
        have h1b : (x.l1 != y.l1) = false := bne_eq_false_iff_eq.mpr h1eq
        simp only [h1b, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
        omega

theorem isNeg_iff (x : U256) : x.isNeg = true ↔ x.toNat ≥ 2 ^ 255 := by
  have h0 := x.l0.toNat_lt; have h1 := x.l1.toNat_lt
  have h2 := x.l2.toNat_lt; have h3 := x.l3.toNat_lt
  unfold isNeg
  simp only [toNat_eq_limbs, radix, Nat.reducePow, decide_eq_true_eq,
    UInt64.le_iff_toNat_le, UInt64.reduceToNat]
  omega

theorem slt_iff (x y : U256) : U256.slt x y = true ↔
    (if x.toNat ≥ 2 ^ 255 then (x.toNat : Int) - modulus else (x.toNat : Int)) <
    (if y.toNat ≥ 2 ^ 255 then (y.toNat : Int) - modulus else (y.toNat : Int)) := by
  have hx := toNat_lt x
  have hy := toNat_lt y
  simp only [modulus, Nat.reducePow] at hx hy ⊢
  unfold slt
  by_cases hxn : x.isNeg = true <;> by_cases hyn : y.isNeg = true
  · have hx' := (isNeg_iff x).mp hxn
    have hy' := (isNeg_iff y).mp hyn
    simp only [hxn, hyn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ult_iff, hx', hy']
    omega
  · have hx' := (isNeg_iff x).mp hxn
    have hy' : ¬ y.toNat ≥ 2 ^ 255 := fun h => hyn ((isNeg_iff y).mpr h)
    have hynf : y.isNeg = false := Bool.eq_false_iff.mpr hyn
    simp only [hxn, hynf, hx', hy', ↓reduceIte, bne_iff_ne, ne_eq, Bool.true_eq_false,
      not_false_eq_true]
    exact ⟨fun _ => by omega, fun _ => trivial⟩
  · have hx' : ¬ x.toNat ≥ 2 ^ 255 := fun h => hxn ((isNeg_iff x).mpr h)
    have hy' := (isNeg_iff y).mp hyn
    have hxnf : x.isNeg = false := Bool.eq_false_iff.mpr hxn
    simp only [hxnf, hyn, hx', hy', ↓reduceIte, bne_iff_ne, ne_eq, Bool.false_eq_true,
      not_false_eq_true]
    exact ⟨False.elim, fun _ => by omega⟩
  · have hx' : ¬ x.toNat ≥ 2 ^ 255 := fun h => hxn ((isNeg_iff x).mpr h)
    have hy' : ¬ y.toNat ≥ 2 ^ 255 := fun h => hyn ((isNeg_iff y).mpr h)
    have hxnf : x.isNeg = false := Bool.eq_false_iff.mpr hxn
    have hynf : y.isNeg = false := Bool.eq_false_iff.mpr hyn
    simp only [hxnf, hynf, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ult_iff, hx', hy']
    omega

theorem toNat_neg (x : U256) : x.neg.toNat = (modulus - x.toNat) % modulus := by
  unfold neg
  rw [toNat_sub, toNat_zero, Nat.zero_add]

theorem toNat_abs (x : U256) :
    x.abs.toNat = if x.toNat ≥ 2 ^ 255 then (modulus - x.toNat) % modulus else x.toNat := by
  unfold abs
  by_cases h : x.isNeg = true
  · have h' := (isNeg_iff x).mp h
    simp only [h, h', ↓reduceIte, toNat_neg]
  · have h' : ¬ x.toNat ≥ 2 ^ 255 := fun hx => h ((isNeg_iff x).mpr hx)
    simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, h', ↓reduceIte]

private theorem ui64_toNat_complement (a : UInt64) : (~~~a).toNat = radix - 1 - a.toNat :=
  @BitVec.toNat_not 64 a.toBitVec

theorem toNat_bnot (x : U256) : (bnot x).toNat = modulus - 1 - x.toNat := by
  have h0 := x.l0.toNat_lt; have h1 := x.l1.toNat_lt
  have h2 := x.l2.toNat_lt; have h3 := x.l3.toNat_lt
  simp only [toNat_eq_limbs, bnot, ui64_toNat_complement, modulus, radix, Nat.reducePow]
  omega

private theorem testBit_add_mul_pow64 (a b i : Nat) (ha : a < 2 ^ 64) :
    (a + 2 ^ 64 * b).testBit i = if i < 64 then a.testBit i else b.testBit (i - 64) := by
  by_cases hi : i < 64
  · simp only [hi, ↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hsplit : 2 ^ 64 = 2 ^ i * 2 ^ (64 - i) := by rw [← Nat.pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
    have hdiv : (a + 2 ^ 64 * b) / 2 ^ i = a / 2 ^ i + 2 ^ (64 - i) * b := by
      rw [hsplit, Nat.mul_assoc, Nat.add_mul_div_left _ _ hpos]
    have hmod2 : 2 ^ (64 - i) % 2 = 0 := by
      obtain ⟨k, hk⟩ : ∃ k, 64 - i = k + 1 := ⟨63 - i, by omega⟩
      rw [hk, Nat.pow_succ]
      omega
    have hmod : (a / 2 ^ i + 2 ^ (64 - i) * b) % 2 = (a / 2 ^ i) % 2 := by
      rw [Nat.add_mod, Nat.mul_mod, hmod2, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
    rw [hdiv, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, hmod]
  · simp only [hi, ↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hsplit : 2 ^ i = 2 ^ 64 * 2 ^ (i - 64) := by rw [← Nat.pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ 64 := Nat.pow_pos (by decide)
    rw [hsplit, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem testBit_toNat (x : U256) (i : Nat) :
    x.toNat.testBit i =
      if i < 64 then x.l0.toNat.testBit i
      else if i < 128 then x.l1.toNat.testBit (i - 64)
      else if i < 192 then x.l2.toNat.testBit (i - 128)
      else if i < 256 then x.l3.toNat.testBit (i - 192)
      else false := by
  rw [toNat_eq_limbs]
  simp only [radix]
  rw [testBit_add_mul_pow64 _ _ _ x.l0.toNat_lt]
  by_cases h0 : i < 64
  · simp only [h0, ↓reduceIte]
  · simp only [h0, ↓reduceIte]
    rw [testBit_add_mul_pow64 _ _ _ x.l1.toNat_lt]
    by_cases h1 : i < 128
    · have h1' : i - 64 < 64 := by omega
      simp only [h1, h1', ↓reduceIte]
    · have h1' : ¬ i - 64 < 64 := by omega
      simp only [h1, h1', ↓reduceIte]
      rw [show i - 64 - 64 = i - 128 by omega]
      rw [testBit_add_mul_pow64 _ _ _ x.l2.toNat_lt]
      by_cases h2 : i < 192
      · have h2' : i - 128 < 64 := by omega
        simp only [h2, h2', ↓reduceIte]
      · have h2' : ¬ i - 128 < 64 := by omega
        simp only [h2, h2', ↓reduceIte]
        rw [show i - 128 - 64 = i - 192 by omega]
        by_cases h3 : i < 256
        · simp only [h3, ↓reduceIte]
        · simp only [h3, ↓reduceIte]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.l3.toNat_lt
            (Nat.pow_le_pow_right (by decide) (by omega)))

theorem toNat_band (x y : U256) : (band x y).toNat = x.toNat &&& y.toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_toNat, testBit_toNat, testBit_toNat]
  simp only [band, UInt64.toNat_and, Nat.testBit_and]
  by_cases h0 : i < 64
  · simp only [h0, ↓reduceIte]
  · by_cases h1 : i < 128
    · simp only [h0, h1, ↓reduceIte]
    · by_cases h2 : i < 192
      · simp only [h0, h1, h2, ↓reduceIte]
      · by_cases h3 : i < 256
        · simp only [h0, h1, h2, h3, ↓reduceIte]
        · simp only [h0, h1, h2, h3, ↓reduceIte, Bool.and_self]

theorem toNat_bor (x y : U256) : (bor x y).toNat = x.toNat ||| y.toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, testBit_toNat, testBit_toNat, testBit_toNat]
  simp only [bor, UInt64.toNat_or, Nat.testBit_or]
  by_cases h0 : i < 64
  · simp only [h0, ↓reduceIte]
  · by_cases h1 : i < 128
    · simp only [h0, h1, ↓reduceIte]
    · by_cases h2 : i < 192
      · simp only [h0, h1, h2, ↓reduceIte]
      · by_cases h3 : i < 256
        · simp only [h0, h1, h2, h3, ↓reduceIte]
        · simp only [h0, h1, h2, h3, ↓reduceIte, Bool.or_self]

theorem toNat_bxor (x y : U256) : (bxor x y).toNat = x.toNat ^^^ y.toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_toNat, testBit_toNat, testBit_toNat]
  simp only [bxor, UInt64.toNat_xor, Nat.testBit_xor]
  by_cases h0 : i < 64
  · simp only [h0, ↓reduceIte]
  · by_cases h1 : i < 128
    · simp only [h0, h1, ↓reduceIte]
    · by_cases h2 : i < 192
      · simp only [h0, h1, h2, ↓reduceIte]
      · by_cases h3 : i < 256
        · simp only [h0, h1, h2, h3, ↓reduceIte]
        · simp only [h0, h1, h2, h3, ↓reduceIte, Bool.xor_self]

private theorem ui64_and_mask32 (u : UInt64) : (u &&& 0xffffffff).toNat = u.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and]
  change u.toNat &&& (2 ^ 32 - 1) = u.toNat % 2 ^ 32
  exact Nat.and_two_pow_sub_one_eq_mod u.toNat 32

private theorem ui64_shr32 (u : UInt64) : (u >>> 32).toNat = u.toNat / 2 ^ 32 := by
  rw [UInt64.toNat_shiftRight]
  simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow]

/-- Exact 128-bit product identity for `mulHigh`: `(mulHigh a b) * 2^64 + (a * b) = a * b` in `ℕ`. -/
theorem toNat_mulHigh (a b : UInt64) :
    (mulHigh a b).toNat * radix + (a * b).toNat = a.toNat * b.toNat := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  let al := a.toNat % 2 ^ 32
  let ah := a.toNat / 2 ^ 32
  let bl := b.toNat % 2 ^ 32
  let bh := b.toNat / 2 ^ 32
  have hal : al < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hbl : bl < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hah : ah < 2 ^ 32 := by dsimp only [ah]; omega
  have hbh : bh < 2 ^ 32 := by dsimp only [bh]; omega
  have ha_eq : a.toNat = ah * 2 ^ 32 + al := by
    have := Nat.div_add_mod a.toNat (2 ^ 32); dsimp only [ah, al]; omega
  have hb_eq : b.toNat = bh * 2 ^ 32 + bl := by
    have := Nat.div_add_mod b.toNat (2 ^ 32); dsimp only [bh, bl]; omega
  have halbl : al * bl < 2 ^ 64 := by
    have h1 : al * bl ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hahbl : ah * bl ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have halbh : al * bh ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hahbh : ah * bh ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have halbl_hi : al * bl / 2 ^ 32 < 2 ^ 32 := by omega
  have hcross_lt : ah * bl + al * bl / 2 ^ 32 < 2 ^ 64 := by omega
  let cr := ah * bl + al * bl / 2 ^ 32
  have hcr_def : cr = ah * bl + al * bl / 2 ^ 32 := rfl
  have hcr_hi : cr / 2 ^ 32 < 2 ^ 32 := by omega
  have hmid_lt : cr % 2 ^ 32 + al * bh < 2 ^ 64 := by
    have : cr % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    omega
  have hmid_hi : (cr % 2 ^ 32 + al * bh) / 2 ^ 32 < 2 ^ 32 := by omega
  have hhi_lt : ah * bh + cr / 2 ^ 32 + (cr % 2 ^ 32 + al * bh) / 2 ^ 32 < 2 ^ 64 := by omega
  have hmh : (mulHigh a b).toNat = ah * bh + cr / 2 ^ 32 + (cr % 2 ^ 32 + al * bh) / 2 ^ 32 := by
    unfold mulHigh
    simp only [UInt64.toNat_add, UInt64.toNat_mul, ui64_and_mask32, ui64_shr32]
    have e1 : al * bl % 2 ^ 64 = al * bl := Nat.mod_eq_of_lt halbl
    have e2 : ah * bl % 2 ^ 64 = ah * bl := Nat.mod_eq_of_lt (by omega)
    have e3 : al * bh % 2 ^ 64 = al * bh := Nat.mod_eq_of_lt (by omega)
    have e4 : ah * bh % 2 ^ 64 = ah * bh := Nat.mod_eq_of_lt (by omega)
    rw [e1, e2, e3, e4]
    have e5 : (ah * bl + al * bl / 2 ^ 32) % 2 ^ 64 = cr := Nat.mod_eq_of_lt hcross_lt
    rw [e5]
    have e6 : (cr % 2 ^ 32 + al * bh) % 2 ^ 64 = cr % 2 ^ 32 + al * bh := Nat.mod_eq_of_lt hmid_lt
    rw [e6]
    have e7 : (ah * bh + cr / 2 ^ 32) % 2 ^ 64 = ah * bh + cr / 2 ^ 32 := Nat.mod_eq_of_lt (by omega)
    rw [e7, Nat.mod_eq_of_lt hhi_lt]
  have hprod : a.toNat * b.toNat =
      ah * bh * 2 ^ 64 + (ah * bl + al * bh) * 2 ^ 32 + al * bl := by
    rw [ha_eq, hb_eq, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have h1 : ah * 2 ^ 32 * (bh * 2 ^ 32) = ah * bh * 2 ^ 64 := by
      calc ah * 2 ^ 32 * (bh * 2 ^ 32)
          = ah * (2 ^ 32 * (bh * 2 ^ 32)) := Nat.mul_assoc _ _ _
        _ = ah * (bh * (2 ^ 32 * 2 ^ 32)) := by rw [Nat.mul_left_comm (2 ^ 32)]
        _ = ah * bh * 2 ^ 64 := by rw [← Nat.mul_assoc]
    have h2 : ah * 2 ^ 32 * bl = ah * bl * 2 ^ 32 := by
      rw [Nat.mul_right_comm]
    have h3 : al * (bh * 2 ^ 32) = al * bh * 2 ^ 32 := by
      rw [← Nat.mul_assoc]
    rw [h1, h2, h3, Nat.add_mul]
    omega
  have hdiv_albl : al * bl = (al * bl / 2 ^ 32) * 2 ^ 32 + al * bl % 2 ^ 32 := by
    have := Nat.div_add_mod (al * bl) (2 ^ 32); omega
  have hdiv_cr : cr = (cr / 2 ^ 32) * 2 ^ 32 + cr % 2 ^ 32 := by
    have := Nat.div_add_mod cr (2 ^ 32); omega
  let mid := cr % 2 ^ 32 + al * bh
  have hmid_def : mid = cr % 2 ^ 32 + al * bh := rfl
  have hdiv_mid : mid = (mid / 2 ^ 32) * 2 ^ 32 + mid % 2 ^ 32 := by
    have := Nat.div_add_mod mid (2 ^ 32); omega
  have hrem_lt : (mid % 2 ^ 32) * 2 ^ 32 + al * bl % 2 ^ 32 < 2 ^ 64 := by
    have h1 : mid % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have h2 : al * bl % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    omega
  have hdecomp : a.toNat * b.toNat =
      (ah * bh + cr / 2 ^ 32 + mid / 2 ^ 32) * 2 ^ 64 + ((mid % 2 ^ 32) * 2 ^ 32 + al * bl % 2 ^ 32) := by
    conv => lhs; rw [hprod, hdiv_albl]
    have hstep1 : (ah * bl + al * bh) * 2 ^ 32 + ((al * bl / 2 ^ 32) * 2 ^ 32 + al * bl % 2 ^ 32) =
        (cr + al * bh) * 2 ^ 32 + al * bl % 2 ^ 32 := by
      rw [hcr_def]; simp only [Nat.add_mul]; omega
    rw [Nat.add_assoc, hstep1]
    have hstep2 : (cr + al * bh) * 2 ^ 32 = (cr / 2 ^ 32) * 2 ^ 64 + mid * 2 ^ 32 := by
      have : cr + al * bh = (cr / 2 ^ 32) * 2 ^ 32 + mid := by rw [hmid_def]; omega
      rw [this, Nat.add_mul, Nat.mul_assoc]
    have hstep3 : mid * 2 ^ 32 = (mid / 2 ^ 32) * 2 ^ 64 + (mid % 2 ^ 32) * 2 ^ 32 := by
      conv => lhs; rw [hdiv_mid]
      rw [Nat.add_mul, Nat.mul_assoc]
    rw [hstep2, hstep3]
    simp only [Nat.add_mul, Nat.add_assoc]
  have hlo : (a * b).toNat = (mid % 2 ^ 32) * 2 ^ 32 + al * bl % 2 ^ 32 := by
    rw [UInt64.toNat_mul, hdecomp, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
  rw [hmh, hlo, hdecomp]

private theorem mulLimb_algebra (R p0 m0 p1 m1 p2 m2 p3 m3 l1 c1 inc1 l2 c2 q3 r3 : Nat)
    (hl1 : l1 + R * c1 = p1 + m0)
    (hinc1 : inc1 = m1 + c1)
    (hl2 : l2 + R * c2 = p2 + inc1)
    (hq : p3 + m2 + c2 = q3 * R + r3) :
    m0 * R + p0 + R * (m1 * R + p1 + R * (m2 * R + p2 + R * (m3 * R + p3))) =
    (p0 + R * (l1 + R * (l2 + R * r3))) + (m3 + q3) * (R * (R * (R * R))) := by
  have s3 : m2 + p3 + c2 + m3 * R = r3 + R * (m3 + q3) := by
    rw [Nat.mul_add, Nat.mul_comm R m3, Nat.mul_comm R q3]; omega
  have s2 : m1 + c1 + p2 + R * (m2 + p3 + m3 * R) = l2 + R * (r3 + R * (m3 + q3)) := by
    calc m1 + c1 + p2 + R * (m2 + p3 + m3 * R)
        = (p2 + inc1) + R * (m2 + p3 + m3 * R) := by omega
      _ = (l2 + R * c2) + R * (m2 + p3 + m3 * R) := by rw [← hl2]
      _ = l2 + R * (m2 + p3 + c2 + m3 * R) := by
            rw [Nat.add_assoc, ← Nat.mul_add]; congr 2; omega
      _ = l2 + R * (r3 + R * (m3 + q3)) := by rw [s3]
  have s1 : m0 + p1 + R * (m1 + p2 + R * (m2 + p3 + m3 * R)) =
      l1 + R * (l2 + R * (r3 + R * (m3 + q3))) := by
    calc m0 + p1 + R * (m1 + p2 + R * (m2 + p3 + m3 * R))
        = (l1 + R * c1) + R * (m1 + p2 + R * (m2 + p3 + m3 * R)) := by omega
      _ = l1 + R * (m1 + c1 + p2 + R * (m2 + p3 + m3 * R)) := by
            rw [Nat.add_assoc, ← Nat.mul_add]; congr 2; omega
      _ = l1 + R * (l2 + R * (r3 + R * (m3 + q3))) := by rw [s2]
  calc m0 * R + p0 + R * (m1 * R + p1 + R * (m2 * R + p2 + R * (m3 * R + p3)))
      = p0 + R * (m0 + p1 + R * (m1 + p2 + R * (m2 + p3 + m3 * R))) := by
          rw [Nat.mul_comm m0 R, Nat.mul_comm m1 R, Nat.mul_comm m2 R]
          simp only [Nat.mul_add]; omega
    _ = p0 + R * (l1 + R * (l2 + R * (r3 + R * (m3 + q3)))) := by rw [s1]
    _ = (p0 + R * (l1 + R * (l2 + R * r3))) + (m3 + q3) * (R * (R * (R * R))) := by
          rw [Nat.mul_comm (m3 + q3)]
          simp only [Nat.mul_add, Nat.mul_assoc]; omega

private theorem toNat_mulLimb (x : U256) (a : UInt64) :
    (mulLimb x a).toNat = (x.toNat * a.toNat) % modulus := by
  let p1 := x.l1 * a
  let p2 := x.l2 * a
  have h0 := toNat_mulHigh x.l0 a
  have h1 : (mulHigh x.l1 a).toNat * radix + p1.toNat = x.l1.toNat * a.toNat := toNat_mulHigh x.l1 a
  have h2 : (mulHigh x.l2 a).toNat * radix + p2.toNat = x.l2.toNat * a.toNat := toNat_mulHigh x.l2 a
  have h3 := toNat_mulHigh x.l3 a
  have hp1 := p1.toNat_lt; have hp2 := p2.toNat_lt
  have hm0 := (mulHigh x.l0 a).toNat_lt
  let l1 := p1 + mulHigh x.l0 a
  let c1 := bit (l1 < p1)
  have hl1 : l1.toNat + radix * c1.toNat = p1.toNat + (mulHigh x.l0 a).toNat := by
    dsimp only [l1, c1]
    simp only [bit, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, radix, Nat.reducePow]
    split <;> simp only [UInt64.reduceToNat] <;> omega
  have hhi1_lt : (mulHigh x.l1 a).toNat + c1.toNat < radix := by
    have hm1_le : (mulHigh x.l1 a).toNat ≤ 2 ^ 64 - 2 := by
      have ha_lt := a.toNat_lt; have xl1_lt := x.l1.toNat_lt
      have hprod_le : x.l1.toNat * a.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      simp only [radix, Nat.reducePow] at h1 hprod_le ⊢
      omega
    have hc1_le : c1.toNat ≤ 1 := by
      dsimp only [c1]; unfold bit; split <;> decide
    simp only [radix, Nat.reducePow]
    omega
  let inc1 := mulHigh x.l1 a + c1
  have hinc1 : inc1.toNat = (mulHigh x.l1 a).toNat + c1.toNat := by
    dsimp only [inc1]
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt hhi1_lt
  let l2 := p2 + inc1
  let c2 := bit (l2 < p2)
  have hl2 : l2.toNat + radix * c2.toNat = p2.toNat + inc1.toNat := by
    dsimp only [l2, c2]
    have hinc1_lt : inc1.toNat < 2 ^ 64 := inc1.toNat_lt
    simp only [bit, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, radix, Nat.reducePow]
    split <;> simp only [UInt64.reduceToNat] <;> omega
  let q3 := ((x.l3 * a).toNat + (mulHigh x.l2 a).toNat + c2.toNat) / radix
  let r3 := ((x.l3 * a).toNat + (mulHigh x.l2 a).toNat + c2.toNat) % radix
  have hl3 : (x.l3 * a + mulHigh x.l2 a + c2).toNat = r3 := by
    dsimp only [r3]
    simp only [UInt64.toNat_add, Nat.mod_add_mod, radix, Nat.reducePow]
  have hres_lt := toNat_lt (mulLimb x a)
  have hres_eq : (mulLimb x a).toNat =
      (x.l0 * a).toNat + radix * (l1.toNat + radix * (l2.toNat + radix * (x.l3 * a + mulHigh x.l2 a + c2).toNat)) := by
    rw [toNat_eq_limbs]
    rfl
  have hxa : x.toNat * a.toNat =
      x.l0.toNat * a.toNat + radix * (x.l1.toNat * a.toNat + radix * (x.l2.toNat * a.toNat + radix * (x.l3.toNat * a.toNat))) := by
    rw [toNat_eq_limbs]
    simp only [Nat.add_mul, Nat.mul_assoc]
  rw [hres_eq, hxa, ← h0, ← h1, ← h2, ← h3, hl3]
  have hq : (x.l3 * a).toNat + (mulHigh x.l2 a).toNat + c2.toNat = q3 * radix + r3 := by
    dsimp only [q3, r3]
    rw [Nat.mul_comm]
    exact (Nat.div_add_mod _ radix).symm
  have hdiff : (mulHigh x.l0 a).toNat * radix + (x.l0 * a).toNat +
      radix * ((mulHigh x.l1 a).toNat * radix + p1.toNat +
        radix * ((mulHigh x.l2 a).toNat * radix + p2.toNat +
          radix * ((mulHigh x.l3 a).toNat * radix + (x.l3 * a).toNat))) =
      ((x.l0 * a).toNat + radix * (l1.toNat + radix * (l2.toNat + radix * r3))) +
      ((mulHigh x.l3 a).toNat + q3) * modulus :=
    mulLimb_algebra radix (x.l0 * a).toNat (mulHigh x.l0 a).toNat p1.toNat (mulHigh x.l1 a).toNat
      p2.toNat (mulHigh x.l2 a).toNat (x.l3 * a).toNat (mulHigh x.l3 a).toNat
      l1.toNat c1.toNat inc1.toNat l2.toNat c2.toNat q3 r3 hl1 hinc1 hl2 hq
  rw [hdiff, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
  rw [← hl3, ← hres_eq]
  exact hres_lt

theorem toNat_mulWide (x y : U256) : (mulWide x y).toNat = (x.toNat * y.toNat) % modulus := by
  unfold mulWide
  rw [toNat_add, toNat_add, toNat_add, toNat_mulLimb, toNat_mulLimb, toNat_mulLimb]
  have hr1 : (U256.mk 0 x.l0 x.l1 x.l2).toNat = radix * (x.l0.toNat + radix * (x.l1.toNat + radix * x.l2.toNat)) := by
    simp only [toNat_eq_limbs, UInt64.reduceToNat, Nat.zero_add]
  have hr2 : (U256.mk 0 0 x.l0 x.l1).toNat = radix * (radix * (x.l0.toNat + radix * x.l1.toNat)) := by
    simp only [toNat_eq_limbs, UInt64.reduceToNat, Nat.zero_add]
  have hr3 : (U256.mk 0 0 0 (x.l0 * y.l3)).toNat = radix * (radix * (radix * (x.l0 * y.l3).toNat)) := by
    simp only [toNat_eq_limbs, UInt64.reduceToNat, Nat.zero_add]
  rw [hr1, hr2, hr3]
  have hmod_r3 : radix * (radix * (radix * (x.l0 * y.l3).toNat)) % modulus =
      (radix * (radix * (radix * (x.l0.toNat * y.l3.toNat)))) % modulus := by
    rw [UInt64.toNat_mul]
    have hdiv := Nat.div_add_mod (x.l0.toNat * y.l3.toNat) radix
    have hmul : radix * (radix * (radix * (x.l0.toNat * y.l3.toNat))) =
        radix * (radix * (radix * (x.l0.toNat * y.l3.toNat % radix))) +
        (x.l0.toNat * y.l3.toNat / radix) * modulus := by
      simp only [modulus, radix, Nat.reducePow] at hdiv ⊢
      omega
    rw [hmul, Nat.add_mul_mod_self_right]
  have hpair01 : (x.toNat * y.l0.toNat % modulus +
      radix * (x.l0.toNat + radix * (x.l1.toNat + radix * x.l2.toNat)) * y.l1.toNat % modulus) % modulus =
      (x.toNat * y.l0.toNat +
      radix * (x.l0.toNat + radix * (x.l1.toNat + radix * x.l2.toNat)) * y.l1.toNat) % modulus := by
    rw [← Nat.add_mod]
  have hpair23 : (radix * (radix * (x.l0.toNat + radix * x.l1.toNat)) * y.l2.toNat % modulus +
      radix * (radix * (radix * (x.l0 * y.l3).toNat))) % modulus =
      (radix * (radix * (x.l0.toNat + radix * x.l1.toNat)) * y.l2.toNat +
      radix * (radix * (radix * (x.l0.toNat * y.l3.toNat)))) % modulus := by
    rw [Nat.add_mod, Nat.mod_mod, hmod_r3, ← Nat.add_mod]
  rw [hpair01, hpair23, ← Nat.add_mod, ← Nat.add_assoc]
  have hxy : x.toNat * y.toNat =
      (x.toNat * y.l0.toNat +
      radix * (x.l0.toNat + radix * (x.l1.toNat + radix * x.l2.toNat)) * y.l1.toNat +
      radix * (radix * (x.l0.toNat + radix * x.l1.toNat)) * y.l2.toNat +
      radix * (radix * (radix * (x.l0.toNat * y.l3.toNat)))) +
      (x.l3.toNat * y.l1.toNat + (x.l2.toNat + radix * x.l3.toNat) * y.l2.toNat +
       (x.l1.toNat + radix * (x.l2.toNat + radix * x.l3.toNat)) * y.l3.toNat) * modulus := by
    conv => lhs; rw [toNat_eq_limbs y]; simp only [Nat.mul_add]
    have hx_decomp : x.toNat = x.l0.toNat + radix * (x.l1.toNat + radix * (x.l2.toNat + radix * x.l3.toNat)) :=
      toNat_eq_limbs x
    have hx1 : x.toNat = (x.l0.toNat + radix * (x.l1.toNat + radix * x.l2.toNat)) + radix * radix * radix * x.l3.toNat := by
      rw [hx_decomp]; simp only [Nat.mul_add, Nat.mul_assoc]; omega
    have hx2 : x.toNat = (x.l0.toNat + radix * x.l1.toNat) + radix * radix * (x.l2.toNat + radix * x.l3.toNat) := by
      rw [hx_decomp]; simp only [Nat.mul_add, Nat.mul_assoc]; omega
    have hterm1 : x.toNat * (radix * y.l1.toNat) =
        radix * (x.l0.toNat + radix * (x.l1.toNat + radix * x.l2.toNat)) * y.l1.toNat +
        x.l3.toNat * y.l1.toNat * modulus := by
      conv => lhs; rw [hx1]
      rw [Nat.add_mul]
      have ha : (x.l0.toNat + radix * (x.l1.toNat + radix * x.l2.toNat)) * (radix * y.l1.toNat) =
          radix * (x.l0.toNat + radix * (x.l1.toNat + radix * x.l2.toNat)) * y.l1.toNat := by
        rw [← Nat.mul_assoc, Nat.mul_comm _ radix]
      have hb : radix * radix * radix * x.l3.toNat * (radix * y.l1.toNat) = x.l3.toNat * y.l1.toNat * modulus := by
        have hm : modulus = radix * radix * radix * radix := rfl
        rw [hm]
        calc radix * radix * radix * x.l3.toNat * (radix * y.l1.toNat)
            = (radix * radix * radix * radix) * (x.l3.toNat * y.l1.toNat) := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm]
          _ = x.l3.toNat * y.l1.toNat * (radix * radix * radix * radix) := Nat.mul_comm _ _
      rw [ha, hb]
    have hterm2 : x.toNat * (radix * (radix * y.l2.toNat)) =
        radix * (radix * (x.l0.toNat + radix * x.l1.toNat)) * y.l2.toNat +
        (x.l2.toNat + radix * x.l3.toNat) * y.l2.toNat * modulus := by
      conv => lhs; rw [hx2]
      rw [Nat.add_mul]
      have ha : (x.l0.toNat + radix * x.l1.toNat) * (radix * (radix * y.l2.toNat)) =
          radix * (radix * (x.l0.toNat + radix * x.l1.toNat)) * y.l2.toNat := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm]
      have hb : radix * radix * (x.l2.toNat + radix * x.l3.toNat) * (radix * (radix * y.l2.toNat)) =
          (x.l2.toNat + radix * x.l3.toNat) * y.l2.toNat * modulus := by
        have hm : modulus = radix * radix * radix * radix := rfl
        rw [hm]
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [ha, hb]
    have hterm3 : x.toNat * (radix * (radix * (radix * y.l3.toNat))) =
        radix * (radix * (radix * (x.l0.toNat * y.l3.toNat))) +
        (x.l1.toNat + radix * (x.l2.toNat + radix * x.l3.toNat)) * y.l3.toNat * modulus := by
      conv => lhs; rw [hx_decomp]
      rw [Nat.add_mul]
      have ha : x.l0.toNat * (radix * (radix * (radix * y.l3.toNat))) =
          radix * (radix * (radix * (x.l0.toNat * y.l3.toNat))) := by
        simp only [Nat.mul_left_comm]
      have hb : radix * (x.l1.toNat + radix * (x.l2.toNat + radix * x.l3.toNat)) * (radix * (radix * (radix * y.l3.toNat))) =
          (x.l1.toNat + radix * (x.l2.toNat + radix * x.l3.toNat)) * y.l3.toNat * modulus := by
        have hm : modulus = radix * radix * radix * radix := rfl
        rw [hm]
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [ha, hb]
    rw [hterm1, hterm2, hterm3]
    simp only [Nat.add_mul]
    omega
  rw [hxy, Nat.add_mul_mod_self_right]

/-- Full 256×256 multiplication (including all `fits64` fast paths) agrees with
    arithmetic modulo `2^256`. -/
theorem toNat_mul (x y : U256) : (mul x y).toNat = (x.toNat * y.toNat) % modulus := by
  unfold mul
  by_cases hxy : (x.fits64 && y.fits64) = true
  · simp only [hxy, ↓reduceIte]
    simp only [Bool.and_eq_true, fits64_iff] at hxy
    have hxl : x.toNat = x.l0.toNat := by
      have := toNat_eq_limbs x
      have hx0 := x.l0.toNat_lt; have hx1 := x.l1.toNat_lt
      have hx2 := x.l2.toNat_lt; have hx3 := x.l3.toNat_lt
      simp only [radix, Nat.reducePow] at hxy this ⊢; omega
    have hyl : y.toNat = y.l0.toNat := by
      have := toNat_eq_limbs y
      have hy0 := y.l0.toNat_lt; have hy1 := y.l1.toNat_lt
      have hy2 := y.l2.toNat_lt; have hy3 := y.l3.toNat_lt
      simp only [radix, Nat.reducePow] at hxy this ⊢; omega
    rw [toNat_eq_limbs, hxl, hyl]
    have hmh := toNat_mulHigh x.l0 y.l0
    have hlt : x.l0.toNat * y.l0.toNat < modulus := by
      have h1 := x.l0.toNat_lt; have h2 := y.l0.toNat_lt
      have hprod := Nat.mul_lt_mul_of_lt_of_lt h1 h2
      exact Nat.lt_of_lt_of_le hprod (by decide)
    rw [Nat.mod_eq_of_lt hlt, ← hmh]
    simp only [UInt64.reduceToNat, Nat.mul_zero, Nat.add_zero]
    rw [Nat.mul_comm radix, Nat.add_comm]
  · have hxyF : (x.fits64 && y.fits64) = false := Bool.eq_false_iff.mpr hxy
    simp only [hxyF, Bool.false_eq_true, ↓reduceIte]
    by_cases hy : y.fits64 = true
    · simp only [hy, ↓reduceIte, toNat_mulLimb]
      have hy' := (fits64_iff y).mp hy
      have hyl : y.toNat = y.l0.toNat := by
        have := toNat_eq_limbs y
        have hy0 := y.l0.toNat_lt; have hy1 := y.l1.toNat_lt
        have hy2 := y.l2.toNat_lt; have hy3 := y.l3.toNat_lt
        simp only [radix, Nat.reducePow] at hy' this ⊢; omega
      rw [hyl]
    · have hyF : y.fits64 = false := Bool.eq_false_iff.mpr hy
      simp only [hyF, Bool.false_eq_true, ↓reduceIte]
      by_cases hx : x.fits64 = true
      · simp only [hx, ↓reduceIte, toNat_mulLimb]
        have hx' := (fits64_iff x).mp hx
        have hxl : x.toNat = x.l0.toNat := by
          have := toNat_eq_limbs x
          have hx0 := x.l0.toNat_lt; have hx1 := x.l1.toNat_lt
          have hx2 := x.l2.toNat_lt; have hx3 := x.l3.toNat_lt
          simp only [radix, Nat.reducePow] at hx' this ⊢; omega
        rw [hxl, Nat.mul_comm]
      · have hxF : x.fits64 = false := Bool.eq_false_iff.mpr hx
        simp only [hxF, Bool.false_eq_true, ↓reduceIte]
        exact toNat_mulWide x y

theorem mul_eq_mulWide (x y : U256) : mul x y = mulWide x y :=
  eq_of_toNat_eq (by rw [toNat_mul, toNat_mulWide])

/-- Overflow-free modular addition for operands already reduced below `n`. -/
theorem toNat_addReduced {x y n : U256} (hx : x.toNat < n.toNat) (hy : y.toNat < n.toNat) :
    (addReduced x y n).toNat = (x.toNat + y.toNat) % n.toNat := by
  have hn := toNat_lt n
  unfold addReduced
  have hgap : (sub n y).toNat = n.toNat - y.toNat := by
    rw [toNat_sub]
    have : n.toNat + modulus - y.toNat = (n.toNat - y.toNat) + modulus := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  by_cases hlt : ult x (sub n y) = true
  · have hlt' := (ult_iff x (sub n y)).mp hlt
    rw [hgap] at hlt'
    simp only [hlt, ↓reduceIte, toNat_add]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · have hge : ¬ x.toNat < n.toNat - y.toNat := fun h => hlt ((ult_iff x (sub n y)).mpr (by omega))
    simp only [Bool.eq_false_iff.mpr hlt, Bool.false_eq_true, ↓reduceIte, toNat_sub, hgap]
    have hsum : x.toNat + y.toNat = (x.toNat - (n.toNat - y.toNat)) + n.toNat := by omega
    have hsub : x.toNat + modulus - (n.toNat - y.toNat) = (x.toNat - (n.toNat - y.toNat)) + modulus := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

end U256
end Guillotine
