import GuillotineSpec.Evm
import Lean.Data.Json

namespace Guillotine.Trace

open GuillotineSpec Evm Lean

def engine := "guillotine-lean"

def hexBytes (b : Bytes) := "0x" ++ (if b.isEmpty then "" else Hex.ofBytes b)

def quantity (n : Nat) := "0x" ++ Hex.ofNat n

private def opcodeNames : Array String := Id.run do
  let mut names := Array.replicate 256 "INVALID"
  for (offset, group) in [
    (0x00, "STOP ADD MUL SUB DIV SDIV MOD SMOD ADDMOD MULMOD EXP SIGNEXTEND"),
    (0x10, "LT GT SLT SGT EQ ISZERO AND OR XOR NOT BYTE SHL SHR SAR CLZ"),
    (0x20, "KECCAK256"),
    (0x30, "ADDRESS BALANCE ORIGIN CALLER CALLVALUE CALLDATALOAD CALLDATASIZE CALLDATACOPY CODESIZE CODECOPY GASPRICE EXTCODESIZE EXTCODECOPY RETURNDATASIZE RETURNDATACOPY EXTCODEHASH"),
    (0x40, "BLOCKHASH COINBASE TIMESTAMP NUMBER PREVRANDAO GASLIMIT CHAINID SELFBALANCE BASEFEE BLOBHASH BLOBBASEFEE"),
    (0x50, "POP MLOAD MSTORE MSTORE8 SLOAD SSTORE JUMP JUMPI PC MSIZE GAS JUMPDEST TLOAD TSTORE MCOPY"),
    (0xf0, "CREATE CALL CALLCODE RETURN DELEGATECALL CREATE2"), (0xfa, "STATICCALL"),
    (0xfd, "REVERT INVALID SELFDESTRUCT")] do
    for (s, i) in (group.splitOn " ").zipIdx do names := names.set! (offset+i) s
  for (start, count, base, stem) in [(0x5f,33,0,"PUSH"),(0x80,16,1,"DUP"),
                                     (0x90,16,1,"SWAP"),(0xa0,5,0,"LOG")] do
    for i in [:count] do names := names.set! (start+i) (stem ++ toString (base+i))
  return names

def opName (fork : Fork) (op : Nat) :=
  if op == 0x44 && !fork.atLeast .merge then "DIFFICULTY" else opcodeNames[op]!

def summary (name : String) (ok : Bool) (used : Nat) (out : Bytes) : List (String × Json) :=
  [("engine", toJson engine), ("workload", toJson name), ("success", toJson ok),
   ("gas_used", toJson used), ("output_hex", toJson (hexBytes out))]

private def commonFields (fork : Fork) (fr : Frame) (st : State) (op : Nat) :=
  [("pc", toJson fr.pc), ("op", toJson op), ("opName", toJson (opName fork op)),
   ("depth", toJson (fr.depth+1)), ("stack", toJson (fr.stack.toArray.map (fun w => quantity w.toNat))),
   ("memSize", toJson fr.memory.size), ("refund", toJson st.refund.toNat)]

def writeEipStep (fork : Fork) (stream : IO.FS.Stream) : Event → IO Unit
  | .step fr st op cost =>
    stream.putStrLn (Json.mkObj (commonFields fork fr st op ++ [
      ("gas", toJson (quantity fr.gas)), ("gasCost", toJson (quantity cost)),
      ("returnData", toJson (hexBytes fr.returnData))])).compress
  | _ => pure ()

def writeStep (fork : Fork) (stream : IO.FS.Stream) (seq : IO.Ref Nat) : Event → IO Unit
  | .step fr st op cost => do
    let i ← seq.get
    seq.set (i+1)
    stream.putStrLn (Json.mkObj (commonFields fork fr st op ++ [
      ("step", toJson i), ("gas", toJson fr.gas), ("gasCost", toJson cost),
      ("tier", toJson (0 : Nat))])).compress
  | _ => pure ()

structure Counters where
  ops : Array Nat := Array.replicate 256 0
  /-- One sentinel-prefixed two-opcode window per active frame. -/
  recent : Array Nat := #[]
  trigrams : Std.HashMap Nat Nat := {}
  fusions : Std.HashMap String Nat := {}
  precompiles : Std.HashMap Nat Nat := {}
  total : Nat := 0
  dispatches : Nat := 0
  tier0 : Nat := 0
  tier1 : Nat := 0
  promotions : Nat := 0
  blocks : Nat := 0
  compileStart : Nat := 0
  compileNs : Nat := 0
  proofs : Nat := 0

private def inc [BEq α] [Hashable α] (t : Std.HashMap α Nat) (k : α) :=
  t.alter k (fun n => some (n.getD 0 + 1))

def count (ref : IO.Ref Counters) : Event → IO Unit
  | .step fr _ op _ => ref.modify fun c =>
    let windows := c.recent.shrink (fr.depth+1)
    let prev := windows.getD fr.depth 1
    let key := (prev <<< 8) + op
    let window := if prev < 256 then key else 0x10000 + (key &&& 0xffff)
    let windows := if windows.size == fr.depth then windows.push window else windows.set! fr.depth window
    {c with ops := c.ops.modify op (· + 1), total := c.total+1, recent := windows,
            trigrams := if prev >= 0x10000 then inc c.trigrams (key &&& 0xffffff) else c.trigrams}
  | .dispatch tier fusion n => ref.modify fun c =>
    {c with dispatches := c.dispatches + 1, tier0 := c.tier0 + (if tier == 0 then n else 0),
            tier1 := c.tier1 + (if tier == 1 then n else 0),
            fusions := if fusion.isEmpty then c.fusions else inc c.fusions fusion}
  | .compileStart => do
    let start ← IO.monoNanosNow
    ref.modify fun c => {c with compileStart := start}
  | .compileEnd compiled => do
    let finish ← IO.monoNanosNow
    ref.modify fun c => {c with promotions := c.promotions + 1, blocks := c.blocks + compiled, compileNs := c.compileNs + finish - c.compileStart}
  | .jumpdestProof => ref.modify fun c => {c with proofs := c.proofs+1}
  | .precompile a => ref.modify fun c => {c with precompiles := inc c.precompiles a}

private def ranked (xs : List (String × Nat)) : Json :=
  let counts : Std.HashMap String Nat := xs.foldl (fun t (key,n) =>
    if n == 0 then t else t.alter key (fun old => some (old.getD 0 + n))) {}
  let ordered := counts.toList.mergeSort fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 ≤ b.1)
  .arr <| (ordered.map fun (key, n) => Json.arr #[toJson key, toJson n]).toArray

private def trigram (fork : Fork) (key : Nat) :=
  String.intercalate "," [opName fork (key >>> 16), opName fork ((key >>> 8) &&& 255), opName fork (key &&& 255)]

def profile (fork : Fork) (c : Counters) (mode : String) (wall : Nat) (result : List (String × Json)) : Json :=
  let op (i : Nat) := c.ops[i]!
  let pc := c.precompiles.toList.map fun (a,n) =>
    ("0x" ++ (if a < 16 then "0" else "") ++ Hex.ofNat a, toJson n)
  Json.mkObj <| result ++ [
    ("schema_version", toJson (1 : Nat)), ("mode", toJson mode), ("wall_ns", toJson wall),
    ("total_evm_ops", toJson c.total), ("total_dispatches", toJson c.dispatches),
    ("tier0_ops", toJson c.tier0), ("tier1_ops", toJson c.tier1),
    ("tier_promotions", toJson c.promotions), ("blocks_compiled", toJson c.blocks),
    ("compile_ns", toJson c.compileNs), ("jumpdest_proofs", toJson c.proofs),
    ("sload_count", toJson (op 0x54)), ("sstore_count", toJson (op 0x55)),
    ("tload_count", toJson (op 0x5c)), ("tstore_count", toJson (op 0x5d)),
    ("keccak_count", toJson (op 0x20)), ("call_count", toJson (op 0xf1 + op 0xf2 + op 0xf4 + op 0xfa)),
    ("create_count", toJson (op 0xf0 + op 0xf5)), ("log_count", toJson ((List.range 5).foldl (fun n i => n+op (0xa0+i)) 0)),
    ("precompile_calls", Json.mkObj pc),
    ("top_opcodes", ranked ((List.range 256).map fun i => (opName fork i, op i))),
    ("top_fusions", ranked c.fusions.toList),
    ("top_trigrams", ranked (c.trigrams.toList.map fun (k,n) => (trigram fork k,n)))]

end Guillotine.Trace
