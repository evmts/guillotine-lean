import Guillotine.Fixture
import GuillotineSpec.Evm

open Guillotine GuillotineSpec Evm System

private structure Options where
  dir : Option FilePath := none
  file : Option FilePath := none
  threads : Nat := 4
  tier : Tier := .adaptive

private def parse : Options → List String → Except String Options
  | opts, [] => pure opts
  | opts, "--dir" :: p :: xs => do
    if opts.file.isSome then throw "--dir and --file are mutually exclusive"
    parse {opts with dir := some p} xs
  | opts, "--file" :: p :: xs => do
    if opts.dir.isSome then throw "--dir and --file are mutually exclusive"
    parse {opts with file := some p} xs
  | opts, "--threads" :: n :: xs => do
    let some count := n.toNat? | throw "invalid thread count"
    if count == 0 || count > 256 then throw "threads must be between 1 and 256"
    parse {opts with threads := count} xs
  | opts, "--tier" :: s :: xs => do
    let t ← match s with
      | "adaptive" => pure Tier.adaptive
      | "0" | "tier0" => pure Tier.tier0
      | "1" | "tier1" => pure Tier.tier1
      | "reference" => pure Tier.reference
      | _ => throw "tier must be adaptive, 0, 1, or reference"
    parse {opts with tier := t} xs
  | _, [x] =>
    if ["--dir", "--file", "--threads", "--tier"].contains x then .error s!"missing value for {x}"
    else .error s!"invalid option {x}"
  | _, x :: _ => .error s!"invalid option {x}"

private partial def collect (p : FilePath) (files : Array FilePath) : IO (Array FilePath) := do
  let mut files := files
  for entry in ← p.readDir do
    if ← entry.path.isDir then files ← collect entry.path files
    else if entry.path.extension == some "json" then files := files.push entry.path
  return files

private def worker (paths : Array FilePath) (tier : Tier) (first stride : Nat) : IO Fixture.Stats := do
  let mut stats : Fixture.Stats := {}
  let mut i := first
  while i < paths.size do
    try
      stats ← Fixture.file invokeTx paths[i]! tier stats
    catch e =>
      IO.eprintln s!"ERROR {paths[i]!} {e}"
      stats := {stats with errors := stats.errors + 1}
    i := i + stride
    if (i - first) % (250 * stride) == 0 then
      IO.eprintln s!"worker {first} completed {(i - first) / stride} files, {stats.passed} passed, {stats.failed} failed"
  return stats

def main (args : List String) : IO UInt32 := do
  let dir := (← IO.getEnv "EEST_DIR").getD "/tmp/eest/fixtures/state_tests"
  let opts ← match parse {} args with
    | .ok o => pure o
    | .error msg => do
      IO.eprintln msg
      IO.eprintln "usage: guillotine-lean-eest [--dir PATH | --file PATH] [--tier adaptive|0|1|reference] [--threads 1..256]"
      return 2
  let paths ← match opts.file with
    | some file => pure #[file]
    | none => collect (opts.dir.getD dir) #[]
  let workers := min paths.size opts.threads
  let mut tasks := #[]
  for i in [:workers] do tasks := tasks.push (← IO.asTask (worker paths opts.tier i workers) .dedicated)
  let mut stats := ({} : Fixture.Stats)
  for task in tasks do
    match ← IO.wait task with
    | .ok s => stats := stats.add s
    | .error e => throw e
  let total := stats.passed + stats.failed
  IO.println s!"EEST tier={repr opts.tier} files={paths.size} passed={stats.passed} failed={stats.failed} total={total} file_errors={stats.errors} beyond_osaka={stats.outside}"
  let countOk := if opts.file.isSome then total > 0 else total == 66652
  return if countOk && stats.errors == 0 && stats.failed == 0 then 0 else 1
