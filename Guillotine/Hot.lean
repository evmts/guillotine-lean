import GuillotineSpec.Core
import Guillotine.Memory

namespace Guillotine.Hot
open GuillotineSpec Evm

/-- State handed back to the reference handlers at the first instruction the
    batched loop does not execute. The cached top word is still in `a0..a3`. -/
structure Exit where
  pc : UInt64
  gas : UInt64
  fuel : UInt64
  n : UInt64
  a0 : UInt64
  a1 : UInt64
  a2 : UInt64
  a3 : UInt64
  data : FloatArray
  mem : ByteArray
  tags : ByteArray

instance : Inhabited Exit := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, FloatArray.empty, ByteArray.empty, ByteArray.empty⟩⟩

@[inline] private def msize (m : @& ByteArray) : UInt64 := m.usize.toUInt64

@[inline] private def memCost (bytes : UInt64) : UInt64 :=
  let w := bytes / 32
  3*w + w*w/512

/-- Expansion gas to address `[0, endb)`. Callers bound `endb` below 2^33. -/
@[inline] private def growCost (cur endb : UInt64) : UInt64 :=
  if endb ≤ cur then 0 else memCost ((endb + 31) / 32 * 32) - memCost cur

@[noinline] private def expand (m : ByteArray) (endb : UInt64) : ByteArray :=
  let target := ((endb + 31) / 32 * 32).toNat
  if target ≤ m.size then m else Bytes.appendZeros m (target - m.size)

@[inline] private def fits32 (w : U256) : Bool := (w.l1 ||| w.l2 ||| w.l3) == 0 && w.l0 < 0x100000000

/-- Big-endian immediate of PUSH1 to PUSH8 at `pc`. -/
@[inline] private def imm (code : @& ByteArray) (pc k : UInt64) : UInt64 :=
  Memory.limbAtU code (pc+1) >>> (64 - 8*k)

/- Handler shorthands. The identifiers below are the loop's own parameters:
   `pc` program counter, `g` gas, `fu` fuel, `n` stack size, `a0..a3` the cached
   top word, `d` the stack slab, `m` memory and `tg` the tag table. -/

set_option hygiene false in
local macro "bin!" f:term:max c:term:max : term =>
  `(if n < 2 || g < $c then stop () else
      let r := $f (U256.mk a0 a1 a2 a3) (Stack.readWord d (4*(n-1)))
      loop fl code cd (pc+1) (g-$c) (fu-1) (n-1) r.l0 r.l1 r.l2 r.l3 d m tg)

set_option hygiene false in
local macro "un!" f:term:max c:term:max : term =>
  `(if n == 0 || g < $c then stop () else
      let r := $f (U256.mk a0 a1 a2 a3)
      loop fl code cd (pc+1) (g-$c) (fu-1) n r.l0 r.l1 r.l2 r.l3 d m tg)

set_option hygiene false in
local macro "tern!" f:term:max : term =>
  `(if n < 3 || g < 8 then stop () else
      let r := $f (U256.mk a0 a1 a2 a3) (Stack.readWord d (4*(n-1))) (Stack.readWord d (4*(n-2)))
      loop fl code cd (pc+1) (g-8) (fu-1) (n-2) r.l0 r.l1 r.l2 r.l3 d m tg)

-- Push a word: spill the cached top, keep room for the next slot.
set_option hygiene false in
local macro "push!" next:term:max c:term:max v0:term:max v1:term:max v2:term:max v3:term:max : term =>
  `(if n >= 1024 || g < $c then stop () else
      let d := Stack.ensure (Stack.writeWord d (4*n) (U256.mk a0 a1 a2 a3)) (4*n+12)
      loop fl code cd $next (g-$c) (fu-1) (n+1) $v0 $v1 $v2 $v3 d m tg)

-- A push fused with a binary operation on the cached top.
set_option hygiene false in
local macro "pbin!" k:term:max c:term:max r:term:max : term =>
  `(if n == 0 || n >= 1024 || g < $c then stop () else
      let r := $r
      loop fl code cd (pc+2+$k) (g-$c) (fu-1) n r.l0 r.l1 r.l2 r.l3 d m tg)

-- Take a jump whose gas is already deducted. A destination marked proven and
-- compiled also consumes its JUMPDEST. Other destinations go through `arrive`.
set_option hygiene false in
local macro "jump!" dest:term:max gas:term:max n':term:max b0:term:max b1:term:max b2:term:max b3:term:max : term =>
  `(if (byteAt tg $dest) &&& 0xC0 == 0xC0 then
      (if $gas != 0 then loop fl code cd ($dest + 1) ($gas - 1) (fu-1) $n' $b0 $b1 $b2 $b3 d m tg
       else loop fl code cd $dest $gas (fu-1) $n' $b0 $b1 $b2 $b3 d m tg)
    else
      let r := arrive fl code tg ($dest).toNat
      if r.ok then loop fl code cd $dest $gas (fu-1) $n' $b0 $b1 $b2 $b3 d m r.tags
      else Exit.mk pc g fu n a0 a1 a2 a3 d m r.tags)

/-- Tail recursion keeps the program counter, gas, fuel, stack size and the top
    stack word in machine registers. The stack slab, memory and tag table are
    passed linearly, so every write is in place. Any instruction or condition
    the loop does not handle returns unchanged state at that instruction. -/
private partial def loop (fl : UInt64) (code cd : @& ByteArray)
    (pc g fu n a0 a1 a2 a3 : UInt64) (d : FloatArray) (m tg : ByteArray) : Exit :=
  let stop := fun (_ : Unit) => Exit.mk pc g fu n a0 a1 a2 a3 d m tg
  if fu == 0 then stop () else
  let op := byteAt code pc
  let tag := byteAt tg pc
  if tag != 0 && op != 0x5b then
    match tag with
    | 1 =>
      -- PUSH1..PUSH8 followed by a binary operation.
      let k := (op - 0x5f).toUInt64
      let op2 := byteAt code (pc+1+k)
      let vv := imm code pc k
      (match op2 with
      | 0x01 => pbin! k 6 (U256.add (U256.small vv) (U256.mk a0 a1 a2 a3))
      | 0x02 => pbin! k 8 (U256.mulWide (U256.small vv) (U256.mk a0 a1 a2 a3))
      | 0x03 => pbin! k 6 (U256.sub (U256.small vv) (U256.mk a0 a1 a2 a3))
      | 0x04 => pbin! k 8 (U256.udiv (U256.small vv) (U256.mk a0 a1 a2 a3))
      | 0x06 => pbin! k 8 (U256.umod (U256.small vv) (U256.mk a0 a1 a2 a3))
      | 0x10 => pbin! k 6 (U256.ofBool (U256.ult (U256.small vv) (U256.mk a0 a1 a2 a3)))
      | 0x11 => pbin! k 6 (U256.ofBool (U256.ult (U256.mk a0 a1 a2 a3) (U256.small vv)))
      | 0x14 => pbin! k 6 (U256.ofBool (U256.eq (U256.small vv) (U256.mk a0 a1 a2 a3)))
      | 0x16 => pbin! k 6 (U256.band (U256.small vv) (U256.mk a0 a1 a2 a3))
      | 0x17 => pbin! k 6 (U256.bor (U256.small vv) (U256.mk a0 a1 a2 a3))
      | 0x18 => pbin! k 6 (U256.bxor (U256.small vv) (U256.mk a0 a1 a2 a3))
      | 0x1b => pbin! k 6 (U256.shl (U256.small vv) (U256.mk a0 a1 a2 a3))
      | 0x1c => pbin! k 6 (U256.shr (U256.small vv) (U256.mk a0 a1 a2 a3))
      | 0x1d => pbin! k 6 (U256.sar (U256.small vv) (U256.mk a0 a1 a2 a3))
      | _ => stop ())
    | 2 =>
      -- PUSH1..PUSH4 JUMP.
      let k := (op - 0x5f).toUInt64
      if n >= 1024 || g < 11 then stop () else
      let dest := imm code pc k
      jump! dest (g-11) n a0 a1 a2 a3
    | 3 =>
      -- PUSH1..PUSH4 JUMPI. The condition is the cached top.
      let k := (op - 0x5f).toUInt64
      if n == 0 || n >= 1024 || g < 13 then stop () else
      let t := 4*(n-1)
      let b0 := Stack.rd d t
      let b1 := Stack.rd d (t+1)
      let b2 := Stack.rd d (t+2)
      let b3 := Stack.rd d (t+3)
      if (a0 ||| a1 ||| a2 ||| a3) == 0 then
        loop fl code cd (pc+2+k) (g-13) (fu-1) (n-1) b0 b1 b2 b3 d m tg
      else
        let dest := imm code pc k
        jump! dest (g-13) (n-1) b0 b1 b2 b3
    | 4 =>
      -- ISZERO PUSH1..PUSH4 JUMPI. Jumps when the cached top is zero.
      let k := (byteAt code (pc+1) - 0x5f).toUInt64
      if n == 0 || n >= 1024 || g < 16 then stop () else
      let t := 4*(n-1)
      let b0 := Stack.rd d t
      let b1 := Stack.rd d (t+1)
      let b2 := Stack.rd d (t+2)
      let b3 := Stack.rd d (t+3)
      if (a0 ||| a1 ||| a2 ||| a3) != 0 then
        loop fl code cd (pc+3+k) (g-16) (fu-1) (n-1) b0 b1 b2 b3 d m tg
      else
        let dest := imm code (pc+1) k
        jump! dest (g-16) (n-1) b0 b1 b2 b3
    | 5 =>
      -- DUP1 SWAP2 ADD: [b, a] becomes [a, a+b].
      if n < 2 || n >= 1024 || g < 9 then stop () else
      let a := U256.mk a0 a1 a2 a3
      let r := U256.add a (Stack.readWord d (4*(n-1)))
      let d := Stack.writeWord d (4*(n-1)) a
      loop fl code cd (pc+3) (g-9) (fu-1) n r.l0 r.l1 r.l2 r.l3 d m tg
    | 6 =>
      -- DUP1 SWAP2 MUL: [b, a] becomes [a, a*b].
      if n < 2 || n >= 1024 || g < 11 then stop () else
      let a := U256.mk a0 a1 a2 a3
      let b := Stack.readWord d (4*(n-1))
      let d := Stack.writeWord d (4*(n-1)) a
      if (a1 ||| a2 ||| a3 ||| b.l1 ||| b.l2 ||| b.l3) == 0 then
        loop fl code cd (pc+3) (g-11) (fu-1) n (U256.mulLo a0 b.l0) (U256.mulHi a0 b.l0) 0 0 d m tg
      else
        let r := U256.mulWide a b
        loop fl code cd (pc+3) (g-11) (fu-1) n r.l0 r.l1 r.l2 r.l3 d m tg
    | 7 =>
      -- MLOAD PUSH1 k SAR with k ≥ 192: only the high limb is needed. A load
      -- that would expand memory runs through the single-opcode handlers.
      if n == 0 || n >= 1024 || g < 9 || (a1 ||| a2 ||| a3) != 0 || a0 >= 0x100000000
          || a0 + 32 > msize m then stop () else
      let high := Memory.limbAtU m a0
      let sign : UInt64 := if high >>> 63 == 0 then 0 else ~~~0
      let s := (byteAt code (pc+2)).toUInt64 - 192
      let low := if s == 0 then high else (high >>> s) ||| (sign <<< (64-s))
      loop fl code cd (pc+4) (g-9) (fu-1) n low sign sign sign d m tg
    | 8 =>
      -- DUPk ADD MLOAD: the cached top becomes the word at top + stack[k].
      let k := (op - 0x7f).toUInt64
      if n < k || n >= 1024 || g < 9 then stop () else
      let a := U256.mk a0 a1 a2 a3
      let t := 4*(n-k+1)
      let x0 := if k == 1 then a0 else Stack.rd d t
      let x1 := if k == 1 then a1 else Stack.rd d (t+1)
      let x2 := if k == 1 then a2 else Stack.rd d (t+2)
      let x3 := if k == 1 then a3 else Stack.rd d (t+3)
      let off := U256.add (U256.mk x0 x1 x2 x3) a
      if !fits32 off || off.l0 + 32 > msize m then stop () else
      let w := Memory.loadWordU m off.l0
      loop fl code cd (pc+3) (g-9) (fu-1) n w.l0 w.l1 w.l2 w.l3 d m tg
    | 9 =>
      -- DUPa DUPb followed by LT, GT or EQ: pushes one comparison result.
      let ka := (op - 0x7f).toUInt64
      let kb := (byteAt code (pc+1) - 0x7f).toUInt64
      let op3 := byteAt code (pc+2)
      if n < ka || n + 1 < kb || n + 2 > 1024 || g < 9 then stop () else
      let a := U256.mk a0 a1 a2 a3
      let tx := 4*(n-ka+1)
      let x0 := if ka == 1 then a0 else Stack.rd d tx
      let x1 := if ka == 1 then a1 else Stack.rd d (tx+1)
      let x2 := if ka == 1 then a2 else Stack.rd d (tx+2)
      let x3 := if ka == 1 then a3 else Stack.rd d (tx+3)
      let ty := 4*(n-kb+2)
      let y0 := if kb == 1 then x0 else if kb == 2 then a0 else Stack.rd d ty
      let y1 := if kb == 1 then x1 else if kb == 2 then a1 else Stack.rd d (ty+1)
      let y2 := if kb == 1 then x2 else if kb == 2 then a2 else Stack.rd d (ty+2)
      let y3 := if kb == 1 then x3 else if kb == 2 then a3 else Stack.rd d (ty+3)
      let x := U256.mk x0 x1 x2 x3
      let y := U256.mk y0 y1 y2 y3
      let r : UInt64 := if op3 == 0x10 then (if U256.ult y x then 1 else 0)
        else if op3 == 0x11 then (if U256.ult x y then 1 else 0)
        else (if U256.eq x y then 1 else 0)
      let d := Stack.ensure (Stack.writeWord d (4*n) a) (4*n+12)
      loop fl code cd (pc+3) (g-9) (fu-1) (n+1) r 0 0 0 d m tg
    | 10 =>
      -- POP POP.
      if n < 2 || g < 4 then stop () else
      let t := 4*(n-2)
      loop fl code cd (pc+2) (g-4) (fu-1) (n-2) (Stack.rd d t) (Stack.rd d (t+1)) (Stack.rd d (t+2)) (Stack.rd d (t+3)) d m tg
    | 11 =>
      -- SWAP1 POP: drops the second word and keeps the top.
      if n < 2 || g < 5 then stop () else
      loop fl code cd (pc+2) (g-5) (fu-1) (n-1) a0 a1 a2 a3 d m tg
    | 12 =>
      -- PUSH20 0xff..ff AND: address mask.
      if n == 0 || n >= 1024 || g < 6 then stop () else
      loop fl code cd (pc+22) (g-6) (fu-1) n a0 a1 (a2 &&& 0xffffffff) 0 d m tg
    | 13 =>
      -- PUSH1..PUSH2 MLOAD within current memory.
      let k := (op - 0x5f).toUInt64
      let off := imm code pc k
      if off + 32 > msize m then stop () else
      let w := Memory.loadWordU m off
      push! (pc+2+k) 6 w.l0 w.l1 w.l2 w.l3
    | 14 =>
      -- PUSH1..PUSH2 MSTORE within current memory. The cached top is the value.
      let k := (op - 0x5f).toUInt64
      let off := imm code pc k
      if n == 0 || n >= 1024 || g < 6 || off + 32 > msize m then stop () else
      let m := Memory.storeLimbsU m off a0 a1 a2 a3
      let t := 4*(n-1)
      loop fl code cd (pc+2+k) (g-6) (fu-1) (n-1) (Stack.rd d t) (Stack.rd d (t+1)) (Stack.rd d (t+2)) (Stack.rd d (t+3)) d m tg
    | _ => stop ()
  else
  match op with
  | 0x01 => bin! U256.add 3
  | 0x02 =>
    if n < 2 || g < 5 then stop () else
    let b := Stack.readWord d (4*(n-1))
    if (a1 ||| a2 ||| a3 ||| b.l1 ||| b.l2 ||| b.l3) == 0 then
      loop fl code cd (pc+1) (g-5) (fu-1) (n-1) (U256.mulLo a0 b.l0) (U256.mulHi a0 b.l0) 0 0 d m tg
    else
      let r := U256.mulWide (U256.mk a0 a1 a2 a3) b
      loop fl code cd (pc+1) (g-5) (fu-1) (n-1) r.l0 r.l1 r.l2 r.l3 d m tg
  | 0x03 => bin! U256.sub 3
  | 0x04 => bin! U256.udiv 5
  | 0x05 => bin! U256.sdiv 5
  | 0x06 => bin! U256.umod 5
  | 0x07 => bin! U256.smod 5
  | 0x08 => tern! U256.addmod
  | 0x09 => tern! U256.mulmod
  | 0x0a =>
    if n < 2 then stop () else
    let e := Stack.readWord d (4*(n-1))
    let c := 10 + (if fl &&& 8 != 0 then 50 else 10) * ((263 - U256.clz64 e) / 8)
    if g < c then stop () else
    let r := U256.exp (U256.mk a0 a1 a2 a3) e
    loop fl code cd (pc+1) (g-c) (fu-1) (n-1) r.l0 r.l1 r.l2 r.l3 d m tg
  | 0x0b => bin! U256.signextend 5
  | 0x10 => bin! (fun (x y : U256) => U256.ofBool (U256.ult x y)) 3
  | 0x11 => bin! (fun (x y : U256) => U256.ofBool (U256.ult y x)) 3
  | 0x12 => bin! (fun (x y : U256) => U256.ofBool (U256.slt x y)) 3
  | 0x13 => bin! (fun (x y : U256) => U256.ofBool (U256.slt y x)) 3
  | 0x14 => bin! (fun (x y : U256) => U256.ofBool (U256.eq x y)) 3
  | 0x15 => un! (fun (x : U256) => U256.ofBool x.isZero) 3
  | 0x16 => bin! U256.band 3
  | 0x17 => bin! U256.bor 3
  | 0x18 => bin! U256.bxor 3
  | 0x19 => un! U256.bnot 3
  | 0x1a => bin! U256.byte 3
  | 0x1b => if fl &&& 1 == 0 then stop () else bin! U256.shl 3
  | 0x1c => if fl &&& 1 == 0 then stop () else bin! U256.shr 3
  | 0x1d => if fl &&& 1 == 0 then stop () else bin! U256.sar 3
  | 0x1e => if fl &&& 4 == 0 then stop () else un! (fun (x : U256) => U256.small (U256.clz64 x)) 5
  | 0x20 =>
    if n < 2 then stop () else
    let lw := Stack.readWord d (4*(n-1))
    if !fits32 (U256.mk a0 a1 a2 a3) || !fits32 lw then stop () else
    let len := lw.l0
    let endb := if len == 0 then 0 else a0 + len
    let c := 30 + 6*((len+31)/32) + growCost (msize m) endb
    if g < c then stop () else
    let m := if endb ≤ msize m then m else expand m endb
    let h := Keccak.hashU256 (if len == 0 then ByteArray.empty else m.extract a0.toNat endb.toNat)
    loop fl code cd (pc+1) (g-c) (fu-1) (n-1) h.l0 h.l1 h.l2 h.l3 d m tg
  | 0x35 =>
    if n == 0 || g < 3 then stop () else
    let w := Memory.loadCalldata cd (U256.mk a0 a1 a2 a3)
    loop fl code cd (pc+1) (g-3) (fu-1) n w.l0 w.l1 w.l2 w.l3 d m tg
  | 0x36 => push! (pc+1) 2 (msize cd) 0 0 0
  | 0x38 => push! (pc+1) 2 (msize code) 0 0 0
  | 0x37 | 0x39 =>
    if n < 3 then stop () else
    let ow := Stack.readWord d (4*(n-1))
    let lw := Stack.readWord d (4*(n-2))
    if !fits32 (U256.mk a0 a1 a2 a3) || !fits32 lw || !ow.fits64 then stop () else
    let len := lw.l0
    let endb := if len == 0 then 0 else a0 + len
    let c := 3 + 3*((len+31)/32) + growCost (msize m) endb
    if g < c then stop () else
    let m := if endb ≤ msize m then m else expand m endb
    let m := if len == 0 then m
      else memWrite m a0.toNat (Bytes.sliceZ (if op == 0x37 then cd else code) ow.l0.toNat len.toNat)
    let t := 4*(n-3)
    loop fl code cd (pc+1) (g-c) (fu-1) (n-3) (Stack.rd d t) (Stack.rd d (t+1)) (Stack.rd d (t+2)) (Stack.rd d (t+3)) d m tg
  | 0x50 =>
    if n == 0 || g < 2 then stop () else
    let t := 4*(n-1)
    loop fl code cd (pc+1) (g-2) (fu-1) (n-1) (Stack.rd d t) (Stack.rd d (t+1)) (Stack.rd d (t+2)) (Stack.rd d (t+3)) d m tg
  | 0x51 =>
    if n == 0 || (a1 ||| a2 ||| a3) != 0 || a0 >= 0x100000000 then stop () else
    let endb := a0 + 32
    let c := 3 + growCost (msize m) endb
    if g < c then stop () else
    let m := if endb ≤ msize m then m else expand m endb
    let w := Memory.loadWordU m a0
    loop fl code cd (pc+1) (g-c) (fu-1) n w.l0 w.l1 w.l2 w.l3 d m tg
  | 0x52 =>
    if n < 2 || (a1 ||| a2 ||| a3) != 0 || a0 >= 0x100000000 then stop () else
    let endb := a0 + 32
    let c := 3 + growCost (msize m) endb
    if g < c then stop () else
    let v := Stack.readWord d (4*(n-1))
    let m := if endb ≤ msize m then m else expand m endb
    let m := Memory.storeLimbsU m a0 v.l0 v.l1 v.l2 v.l3
    let t := 4*(n-2)
    loop fl code cd (pc+1) (g-c) (fu-1) (n-2) (Stack.rd d t) (Stack.rd d (t+1)) (Stack.rd d (t+2)) (Stack.rd d (t+3)) d m tg
  | 0x53 =>
    if n < 2 || (a1 ||| a2 ||| a3) != 0 || a0 >= 0x100000000 then stop () else
    let endb := a0 + 1
    let c := 3 + growCost (msize m) endb
    if g < c then stop () else
    let v := Stack.rd d (4*(n-1))
    let m := if endb ≤ msize m then m else expand m endb
    let m := setByte m a0 v.toUInt8
    let t := 4*(n-2)
    loop fl code cd (pc+1) (g-c) (fu-1) (n-2) (Stack.rd d t) (Stack.rd d (t+1)) (Stack.rd d (t+2)) (Stack.rd d (t+3)) d m tg
  | 0x56 =>
    if n == 0 || g < 8 || (a1 ||| a2 ||| a3) != 0 then stop () else
    let t := 4*(n-1)
    jump! a0 (g-8) (n-1) (Stack.rd d t) (Stack.rd d (t+1)) (Stack.rd d (t+2)) (Stack.rd d (t+3))
  | 0x57 =>
    if n < 2 || g < 10 then stop () else
    let cond := Stack.readWord d (4*(n-1))
    let t := 4*(n-2)
    let b0 := Stack.rd d t
    let b1 := Stack.rd d (t+1)
    let b2 := Stack.rd d (t+2)
    let b3 := Stack.rd d (t+3)
    if cond.isZero then loop fl code cd (pc+1) (g-10) (fu-1) (n-2) b0 b1 b2 b3 d m tg
    else if (a1 ||| a2 ||| a3) != 0 then stop ()
    else jump! a0 (g-10) (n-2) b0 b1 b2 b3
  | 0x58 => push! (pc+1) 2 pc 0 0 0
  | 0x59 => push! (pc+1) 2 (msize m) 0 0 0
  | 0x5a => push! (pc+1) 2 (g-2) 0 0 0
  | 0x5b => if g == 0 then stop () else loop fl code cd (pc+1) (g-1) (fu-1) n a0 a1 a2 a3 d m tg
  | 0x5e =>
    if fl &&& 128 == 0 || n < 3 then stop () else
    let sw := Stack.readWord d (4*(n-1))
    let lw := Stack.readWord d (4*(n-2))
    if !fits32 (U256.mk a0 a1 a2 a3) || !fits32 sw || !fits32 lw then stop () else
    let len := lw.l0
    let high := if a0 > sw.l0 then a0 else sw.l0
    let endb := if len == 0 then 0 else high + len
    let c := 3 + 3*((len+31)/32) + growCost (msize m) endb
    if g < c then stop () else
    let m := if endb ≤ msize m then m else expand m endb
    let m := if len == 0 then m else memWrite m a0.toNat (m.extract sw.l0.toNat (sw.l0 + len).toNat)
    let t := 4*(n-3)
    loop fl code cd (pc+1) (g-c) (fu-1) (n-3) (Stack.rd d t) (Stack.rd d (t+1)) (Stack.rd d (t+2)) (Stack.rd d (t+3)) d m tg
  | 0x5f => if fl &&& 2 == 0 then stop () else push! (pc+1) 2 0 0 0 0
  | _ =>
    if 0x60 ≤ op && op ≤ 0x7f then
      let k := (op - 0x5f).toUInt64
      if k ≤ 8 then push! (pc+1+k) 3 (imm code pc k) 0 0 0
      else
        let w := U256.shr (U256.small (8*(32-k))) (Memory.loadWordU code (pc+1))
        push! (pc+1+k) 3 w.l0 w.l1 w.l2 w.l3
    else if 0x80 ≤ op && op ≤ 0x8f then
      let k := (op - 0x7f).toUInt64
      if n < k then stop ()
      else if k == 1 then push! (pc+1) 3 a0 a1 a2 a3
      else
        let t := 4*(n-k+1)
        push! (pc+1) 3 (Stack.rd d t) (Stack.rd d (t+1)) (Stack.rd d (t+2)) (Stack.rd d (t+3))
    else if 0x90 ≤ op && op ≤ 0x9f then
      let k := (op - 0x8f).toUInt64
      if n ≤ k || g < 3 then stop () else
      let t := 4*(n-k)
      let b0 := Stack.rd d t
      let b1 := Stack.rd d (t+1)
      let b2 := Stack.rd d (t+2)
      let b3 := Stack.rd d (t+3)
      let d := Stack.writeWord d t (U256.mk a0 a1 a2 a3)
      loop fl code cd (pc+1) (g-3) (fu-1) n b0 b1 b2 b3 d m tg
    else stop ()

/-- Executes up to `budget` dispatches and reports how many were consumed.
    The caller runs the instruction at the returned program counter. -/
def run (fl : UInt64) (budget : Nat) (fr : Frame) : Frame × Nat :=
  -- Shifts keep every natural-number literal small. A literal of 2^32 or more
  -- is rebuilt from its decimal string on each call.
  if budget == 0 || fr.gas >>> 62 != 0 || fr.pc >= fr.code.size || fr.pc >>> 31 != 0 then (fr, 0)
  else
    let cap : UInt64 := if budget >>> 62 == 0 then budget.toUInt64 else 0x4000000000000000
    let n := fr.stack.size.toUInt64
    let d := Stack.ensure fr.stack.data (4*n+12)
    let top := Stack.readWord d (4*n)
    let out := loop fl fr.code fr.calldata fr.pc.toUInt64 fr.gas.toUInt64 cap n
      top.l0 top.l1 top.l2 top.l3 d fr.memory fr.tags
    let d := Stack.writeWord out.data (4*out.n) ⟨out.a0, out.a1, out.a2, out.a3⟩
    ({fr with pc := out.pc.toNat, gas := out.gas.toNat, stack := ⟨d, out.n.toNat⟩,
              memory := out.mem, tags := out.tags}, (cap - out.fuel).toNat)

end Guillotine.Hot
