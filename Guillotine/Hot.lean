import GuillotineSpec.Core
import Guillotine.Memory

namespace Guillotine.Hot
open GuillotineSpec Evm

/-- Only data that can change in a run of schedule-only operations. -/
private structure Exit where
  pc : UInt64
  gas : UInt64
  remaining : UInt64
  stack : Array U256
  memory : ByteArray
  lastDest : Option Nat
  backEdges : Nat
  deriving Inhabited

@[inline] private def destOK (schedule : @& Array UInt64) (pc : UInt64) : Bool :=
  (schedule.getD pc.toNat 0 &&& 511) == 347

@[inline] private def top (s : @& Array U256) : U256 := s.back!
@[inline] private def snd (s : @& Array U256) : U256 := s[s.size - 2]!

/-- Tail recursion keeps PC, remaining gas and fuel in machine registers. Slow
    opcodes, exceptional cases, and memory expansion return at their original PC. -/
private partial def loop (fork : Fork) (code calldata : @& Bytes) (schedule : @& Array UInt64)
    (pc gas fuel : UInt64) (s : Array U256) (mem : ByteArray)
    (lastDest : Option Nat) (edges : Nat) : Exit := Id.run do
  let stop := fun () => Exit.mk pc gas fuel s mem lastDest edges
  if fuel == 0 then return stop ()
  let idx := pc.toNat
  if h : idx < schedule.size then
    let item := schedule[idx]
    let tag := item >>> 16 &&& 0xffff
    let imm := item >>> 32
    let op := (item &&& 255).toUInt8
    let n := s.size
    let next := fun p g stack memory => loop fork code calldata schedule p g (fuel-1) stack memory lastDest edges
    if tag != 0 then
      if tag == 0x50 then
        if n < 2 || gas < 4 then return stop ()
        return next (pc+2) (gas-4) s.pop.pop mem
      if n >= stackLimit then return stop ()
      if tag == 0x56 then
        if gas < 11 || !destOK schedule imm then return stop ()
        return next imm (gas-11) s mem
      if tag > 0xff || n == 0 then return stop ()
      let cost := if tag == 2 then 8 else 6
      if gas < cost then return stop ()
      let some fn := U256.binary? tag.toNat | return stop ()
      return next (pc+3) (gas-cost) (s.set! (n-1) (fn (U256.small imm) (top s))) mem
    if 0x60 ≤ op && op ≤ 0x7f then
      if n >= stackLimit || gas < 3 then return stop ()
      let width := (op-0x5f).toUInt64
      let value := if width == 1 then U256.small imm
        else U256.shr (U256.small (8*(32-width))) (Memory.loadWord code (idx+1))
      return next (pc+1+width) (gas-3) (s.push value) mem
    if 0x80 ≤ op && op ≤ 0x8f then
      let depth := (op - 0x80).toNat + 1
      if n < depth || n >= stackLimit || gas < 3 then return stop ()
      return next (pc+1) (gas-3) (s.push s[n-depth]!) mem
    if 0x90 ≤ op && op ≤ 0x9f then
      let depth := (op - 0x90).toNat + 2
      if n < depth || gas < 3 then return stop ()
      return next (pc+1) (gas-3) (s.swapIfInBounds (n-1) (n-depth)) mem
    if op <= 0x1e && op != 0 then
      if op >= 0x1b && !fork.atLeast .constantinople then return stop ()
      if op == 0x1e && !fork.atLeast .osaka then return stop ()
      if op == 0x15 || op == 0x19 || op == 0x1e then
        let cost := if op == 0x1e then 5 else 3
        if n == 0 || gas < cost then return stop ()
        let some fn := U256.unary? op.toNat | return stop ()
        return next (pc+1) (gas-cost) (s.set! (n-1) (fn (top s))) mem
      if op == 8 || op == 9 then
        if n < 3 || gas < 8 then return stop ()
        let f := if op == 8 then U256.addmod else U256.mulmod
        let v := f (top s) (snd s) s[n-3]!
        return next (pc+1) (gas-8) (s.pop.pop.set! (n-3) v) mem
      if n < 2 then return stop ()
      let a := top s
      let b := snd s
      let cost : UInt64 := if op == 0x0a then (Gas.expGas fork b.toNat).toUInt64
        else if op == 0x02 || (op >= 0x04 && op <= 7) || op == 0x0b then 5 else 3
      if gas < cost then return stop ()
      let some fn := U256.binary? op.toNat | return stop ()
      let v := fn a b
      return next (pc+1) (gas-cost) (s.pop.set! (n-2) v) mem
    match op with
    | 0x35 =>
      if n == 0 || gas < 3 then return stop ()
      let v := Memory.loadCalldata calldata (top s)
      return next (pc+1) (gas-3) (s.set! (n-1) v) mem
    | 0x50 =>
      if n == 0 || gas < 2 then return stop ()
      return next (pc+1) (gas-2) s.pop mem
    | 0x51 | 0x52 | 0x53 =>
      if n < (if op == 0x51 then 1 else 2) || gas < 3 then return stop ()
      let a := top s
      if !a.fits64 then return stop ()
      let off := a.l0.toNat
      if off + (if op == 0x53 then 1 else 32) > mem.size then return stop ()
      if op == 0x51 then
        return next (pc+1) (gas-3) (s.set! (n-1) (Memory.loadWord mem off)) mem
      let v := snd s
      let mem := if op == 0x52 then Memory.storeWord mem off v else Memory.storeByte mem off v
      return next (pc+1) (gas-3) s.pop.pop mem
    | 0x56 | 0x57 =>
      let conditional := op == 0x57
      let cost : UInt64 := if conditional then 10 else 8
      if n < (if conditional then 2 else 1) || gas < cost then return stop ()
      if conditional && (snd s).isZero then return next (pc+1) (gas-cost) s.pop.pop mem
      let target := top s
      if !target.fits64 || !destOK schedule target.l0 then return stop ()
      let stack := if conditional then s.pop.pop else s.pop
      return loop fork code calldata schedule target.l0 (gas-cost) (fuel-1) stack mem
        (some target.l0.toNat) (if target.l0 <= pc then edges+1 else edges)
    | 0x58 | 0x59 | 0x5a | 0x5f =>
      if n >= stackLimit || gas < 2 then return stop ()
      if op == 0x5f && !fork.atLeast .shanghai then return stop ()
      let v := match op with
        | 0x58 => pc | 0x59 => mem.size.toUInt64 | 0x5a => gas-2 | _ => 0
      return next (pc+1) (gas-2) (s.push (U256.small v)) mem
    | 0x5b =>
      if gas == 0 then return stop ()
      return next (pc+1) (gas-1) s mem
    | _ => return stop ()
  else return stop ()

/-- Executes up to `budget` ordinary or fused Tier 1 dispatches and returns
    exactly how much fuel they consumed. The caller handles the first slow op. -/
def run (fork : Fork) (budget : Nat) (fr : Frame) : Frame × Nat :=
  if fr.schedule.isEmpty || budget == 0 || fr.gas >= 2^64 || fr.pc >= fr.schedule.size then (fr,0)
  else
    let cap := (min budget (2^64-1)).toUInt64
    let out := loop fork fr.code fr.calldata fr.schedule fr.pc.toUInt64 fr.gas.toUInt64 cap
      fr.stack fr.memory fr.lastDest fr.backEdges
    ({fr with pc := out.pc.toNat, gas := out.gas.toNat, stack := out.stack, memory := out.memory,
              lastDest := out.lastDest, backEdges := out.backEdges}, (cap-out.remaining).toNat)

end Guillotine.Hot
