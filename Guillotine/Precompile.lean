import GuillotineSpec.Gas
import GuillotineSpec.Keccak
import Guillotine.Digests

namespace Guillotine.Precompile

open GuillotineSpec

/-- Native cryptographic primitives. ECRECOVER returns the uncompressed public key
    without its format byte so address derivation uses the interpreter's Keccak. -/
@[extern "guillotine_precompile"]
private opaque nativeCrypto (id : UInt32) (input : @& ByteArray) : Option ByteArray

@[extern "guillotine_modexp"]
private opaque nativeModexp (base exponent modulus : @& ByteArray) : ByteArray

private def g1Discount : Array Nat := #[
    1000, 949, 848, 797, 764, 750, 738, 728, 719, 712, 705, 698, 692, 687, 682,
    677,  673, 669, 665, 661, 658, 654, 651, 648, 645, 642, 640, 637, 635, 632,
    630,  627, 625, 623, 621, 619, 617, 615, 613, 611, 609, 608, 606, 604, 603,
    601,  599, 598, 596, 595, 593, 592, 591, 589, 588, 586, 585, 584, 582, 581,
    580,  579, 577, 576, 575, 574, 573, 572, 570, 569, 568, 567, 566, 565, 564,
    563,  562, 561, 560, 559, 558, 557, 556, 555, 554, 553, 552, 551, 550, 549,
    548,  547, 547, 546, 545, 544, 543, 542, 541, 540, 540, 539, 538, 537, 536,
    536,  535, 534, 533, 532, 532, 531, 530, 529, 528, 528, 527, 526, 525, 525,
    524,  523, 522, 522, 521, 520, 520, 519]

private def g2Discount : Array Nat := #[
    1000, 1000, 923, 884, 855, 832, 812, 796, 782, 770, 759, 749, 740, 732, 724,
    717,  711,  704, 699, 693, 688, 683, 679, 674, 670, 666, 663, 659, 655, 652,
    649,  646,  643, 640, 637, 634, 632, 629, 627, 624, 622, 620, 618, 615, 613,
    611,  609,  607, 606, 604, 602, 600, 598, 597, 595, 593, 592, 590, 589, 587,
    586,  584,  583, 582, 580, 579, 578, 576, 575, 574, 573, 571, 570, 569, 568,
    567,  566,  565, 563, 562, 561, 560, 559, 558, 557, 556, 555, 554, 553, 552,
    552,  551,  550, 549, 548, 547, 546, 545, 545, 544, 543, 542, 541, 541, 540,
    539,  538,  537, 537, 536, 535, 535, 534, 533, 532, 532, 531, 530, 530, 529,
    528,  528,  527, 526, 526, 525, 524, 524]


private def lenWord (input : ByteArray) (off len : Nat) : Nat :=
  Bytes.toNat (Bytes.sliceZ input off len)

private def price (fork : Fork) (address : Nat) (input : ByteArray) : Option Nat :=
  let n := input.size
  let cheap := fork.atLeast .istanbul
  match address with
  | 1 => some 3000
  | 2 => some (60 + 12 * Gas.words n)
  | 3 => some (600 + 120 * Gas.words n)
  | 4 => some (15 + 3 * Gas.words n)
  | 5 =>
    let b := lenWord input 0 32
    let e := lenWord input 32 32
    let m := lenWord input 64 32
    Gas.modexpGas fork b e m (lenWord input (96 + b) (min 32 e))
  | 6 => some (if cheap then 150 else 500)
  | 7 => some (if cheap then 6000 else 40000)
  | 8 => some (if cheap then 45000 + 34000 * (n / 192) else 100000 + 80000 * (n / 192))
  | 9 => some (lenWord input 0 4)
  | 10 => some 50000
  | 11 => some 375
  | 12 | 14 =>
    let k := n / (if address = 12 then 160 else 288)
    let discounts := if address = 12 then g1Discount else g2Discount
    some (k * (if address = 12 then 12000 else 22500) * discounts[min k 128 - 1]! / 1000)
  | 13 => some 600
  | 15 => some (37700 + 32600 * (n / 384))
  | 16 => some 5500
  | 17 => some 23800
  | 256 => some 6900
  | _ => none

private def modexp (input : ByteArray) : ByteArray :=
  let b := lenWord input 0 32
  let e := lenWord input 32 32
  let m := lenWord input 64 32
  if m = 0 then ByteArray.empty
  else if 96 + b + e ≥ input.size then Bytes.zeros m
  else nativeModexp (input.extract 96 (96 + b)) (input.extract (96 + b) (96 + b + e))
    (Bytes.sliceZ input (96 + b + e) m)

/-- For an active precompile return success, remaining gas and output.
    Invalid inputs to ECRECOVER and P256VERIFY succeed with empty output.
    Invalid curve/KZG/Blake inputs and gas exhaustion consume all gas. -/
def run (fork : Fork) (address gas : Nat) (input : ByteArray) : Option (Bool × Nat × ByteArray) := do
  if !Gas.isPrecompile fork address then none
  else
    let fail := (false, 0, ByteArray.empty)
    let some cost := price fork address input | return fail
    if gas < cost then return fail
    let output := match address with
      | 1 => (nativeCrypto 1 input).map fun pub =>
        if pub.isEmpty then pub else Bytes.zeros 12 ++ (Keccak.hash pub).extract 12 32
      | 2 => some (Digests.sha256 input)
      | 3 => some (Bytes.zeros 12 ++ Digests.ripemd160 input)
      | 4 => some input
      | 5 => some (modexp input)
      | _ => nativeCrypto address.toUInt32 input
    let some bytes := output | return fail
    return (true, gas - cost, bytes)

end Guillotine.Precompile
