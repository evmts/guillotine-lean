import Guillotine.U256

namespace Guillotine.U256Tests

open U256

private def check (name : String) (inputs : List Nat) (got : U256) (expected : Nat) : IO Unit :=
  unless got.toNat == expected do
    throw <| IO.userError s!"{name} {inputs}: got {got.toNat}, expected {expected}"

/-- Check boundary values on both sides of every limb, plus full-width pseudorandom words. -/
def run : IO Unit := do
  let mut inputs : Array Nat := #[0, 1, 2, 3, 255, 256, 257]
  for k in [32, 63, 64, 65, 127, 128, 129, 191, 192, 193, 255, 256] do
    inputs := inputs ++ #[(2^k-1) % modulus, 2^k % modulus, (2^k+1) % modulus]
  let mut seed : Nat := 0xb530aa09
  for _ in [:16] do
    seed := (seed * 0x3243f6a8885a308d313198a2e03707344 + 0x9e3779b97f4a7c15) % modulus
    inputs := inputs.push seed
  for a in inputs do
    let x := ofNat a
    check "round trip" [a] x a
    check "clz" [a] (small x.clz64) (if a == 0 then 256 else 255 - Nat.log2 a)
    for b in inputs do
      let y := ofNat b
      check "add" [a,b] (add x y) ((a+b) % modulus)
      check "sub" [a,b] (sub x y) ((a+modulus-b) % modulus)
      check "mul" [a,b] (mul x y) ((a*b) % modulus)
      let (q,r) := divRem x y
      check "div" [a,b] q (if b == 0 then 0 else a/b)
      check "mod" [a,b] r (if b == 0 then 0 else a%b)
      check "shl" [a,b] (shl x y) (if a >= 256 then 0 else (b <<< a) % modulus)
      check "shr" [a,b] (shr x y) (if a >= 256 then 0 else b >>> a)
      check "mulWide" [a,b] (mulWide x y) ((a*b) % modulus)
      -- Small shift counts and byte indices reach every word and bit offset.
      let k := a % 300
      let sk := ofNat k
      check "shl small" [k,b] (shl sk y) (if k >= 256 then 0 else (b <<< k) % modulus)
      check "shr small" [k,b] (shr sk y) (if k >= 256 then 0 else b >>> k)
      let negative := b >= 2^255
      check "sar" [k,b] (sar sk y) (if !negative then (if k >= 256 then 0 else b >>> k)
        else if k >= 256 then modulus-1 else modulus - 1 - ((modulus-1-b) >>> k))
      let i := a % 40
      check "byte" [i,b] (byte (ofNat i) y) (if i >= 32 then 0 else (b >>> (8*(31-i))) % 256)
      let bits := 8*(i+1)
      let low := b % 2^bits
      check "signextend" [i,b] (signextend (ofNat i) y) (if i >= 31 then b
        else if low >= 2^(bits-1) then low + (modulus - 2^bits) else low)
      check "sar wide count" [a,b] (sar x y) (if !negative then (if a >= 256 then 0 else b >>> a)
        else if a >= 256 then modulus-1 else modulus - 1 - ((modulus-1-b) >>> a))
      let n := inputs[(a+b) % inputs.size]!
      check "addmod" [a,b,n] (addmod x y (ofNat n)) (if n == 0 then 0 else (a+b)%n)
      check "mulmod" [a,b,n] (mulmod x y (ofNat n)) (if n == 0 then 0 else (a*b)%n)
  check "SDIV minimum / -1" [] (sdiv (ofNat (2^255)) (ofNat (modulus-1))) (2^255)
  check "SMOD -7 % 3" [] (smod (ofNat (modulus-7)) 3) (modulus-1)
  check "EXP 0**0" [] (exp 0 0) 1
  check "EXP wrap" [] (exp 2 256) 0
  check "BYTE index 0" [] (byte 0 (ofNat (2^255))) 128
  check "BYTE index 32" [] (byte 32 (ofNat (modulus-1))) 0
  check "SAR overshift" [] (sar (ofNat (2^192)) (ofNat (2^255))) (modulus-1)
  check "SIGNEXTEND negative" [] (signextend 0 128) (modulus-128)
  check "SIGNEXTEND positive" [] (signextend 0 383) 127

end Guillotine.U256Tests
