# `evmts/guillotine-lean` — Agent Instructions

Open-source **Lean 4 (`v4.35.0`)** implementation of the **Guillotine EVM interpreter** — combining an executable, natively compiled Lean 4 two-tier Guillotine EVM with machine-checked Lean 4 theorems proving core arithmetic, stack-bounds, JUMPDEST, and gas invariants!

## Hard Rules
1. **Cloudflare Containers ONLY (`./scripts/cf_run.sh`):** NEVER build locally or download EEST fixtures onto the Mac!
2. **Use `jj` ONLY (never raw `git`):** Commit and push directly to `main` via `jj` after every verified milestone.
3. **Zero Tolerance:** Zero `sorry`, zero `axiom` cheats, zero stubs, zero skipped EEST cases, zero parity diffs.
4. **README Notice (REQUIRED):** Near the top of `README.md`, clearly state that `guillotine-lean` passes all official Ethereum state tests (66,652/66,652 EEST `tests@v21.0.3`, Frontier–Osaka), is primarily used as an experimental cross-language testbed to help improve the official Zig Guillotine EVM (`https://github.com/evmts/guillotine`), and anyone is welcome to fork it.
5. **Cross-Fleet Knowledge & Canonical Tracing:** Read `/tmp/guillotine-cf/FLEET_BOARD.md` completely! Implement BOTH `--trace <path|->` (EIP-3155 NDJSON) and `--trace-profile <path|->` (structured performance/fusion JSON) in `guillotine-lean-bench` with ZERO overhead when disabled.

## References & Environment
- **Local Lean 4 Reference:** `/Users/williamcory/Guillotine/verify/lean/` (`GuillotineSpec`, `GuillotineVerify`, `leanprover/lean4:v4.35.0`) and `/Users/williamcory/Guillotine/` (consensus/architecture).
- **Peer Ports (for `/opt/evm-deps` C FFI precompile wrappers via Lean `@[extern]`):** `/tmp/guillotine-cf/guillotine-c/src/pre.c`.
- **Cloudflare Environment:** Lean `v4.35.0` in `/opt/elan/bin`, `/opt/evm-deps` (`libsecp256k1.a`, `libblst.a`, `libckzg.a`, `libmcl.a`, `libyyjson.a`, `trusted_setup.txt`), `libgmp-dev`, `libssl-dev`, `clang`, `lld`.
- **Lean Performance Best Practices:** Keep core interpreter in pure Lean 4 (`UInt64` 4-limb `U256`, unboxed `Array`/`ByteArray` with linear/RC-unique mutation `Array.uset`/in-place `ByteArray` writes so Lean's Perceus RC mutates in-place with zero copies!, compact `Array UInt64` dispatch schedule, Tier 0 lazy JUMPDEST + Tier 1 fused superinstruction dispatch, `moreLeancArgs := #["-O3", "-march=x86-64-v3"]` in `lakefile.lean`). Use Lean `@[extern]` C FFI ONLY for heavy cryptographic precompiles (`0x01`, `0x05`–`0x11`, `0x100`) and fast JSON/clock/process helpers if needed — keep the ENTIRE EVM interpreter, U256, state/journal, and bytecode analyzer in Lean 4!

## Lean 4 Proof Standards (Trail of Bits)
- **Required skill**: Read [`.agents/skills/writing-lean-proofs/SKILL.md`](.agents/skills/writing-lean-proofs/SKILL.md) (mirrored at [`skills/writing-lean-proofs/SKILL.md`](skills/writing-lean-proofs/SKILL.md)) before editing any `.lean` file.
- **Mechanical gates**:
  - [`lakefile.lean`](lakefile.lean#L7-L20) enforces `warningAsError := true` and 11 Lean 4.35 linters across every library and executable.
  - [`GuillotineLint/AxiomCheck.lean`](GuillotineLint/AxiomCheck.lean) runs `Lean.collectAxioms` across every declaration in `Guillotine` and `GuillotineSpec` (strictly `[propext, Classical.choice, Quot.sound]`) with explicit module, flagship-theorem, and declaration-count vacuity anchors.
  - [`scripts/check_proofs.sh`](scripts/check_proofs.sh) runs [`scripts/check_lean_hygiene.py`](scripts/check_lean_hygiene.py) (+ unit tests), `lake build GuillotineLint`, `lake env lean scripts/axioms.lean`, and the 10 prove-it-can-fail Lean 4.35 gate tests in [`scripts/test_lean_gates.py`](scripts/test_lean_gates.py).
- **Hot-path performance rule**: Never alter hot interpreter executable definitions when adding proofs; keep proofs pure-kernel (`omega`, `simp only`, `rw`, induction, `decide` on small terms) with zero `native_decide` or `bv_decide`.

## Milestones
1. Complete Lean 4 Guillotine EVM + machine-checked theorems (zero `sorry`!) + unit tests passing on Cloudflare.
2. Parallel `guillotine-lean-eest` runner passing **66,652 / 66,652** EEST `tests@v21.0.3` Frontier–Osaka cases on Cloudflare (adaptive + forced Tier 0 + forced Tier 1).
3. `guillotine-lean-bench` CLI with exact JSON contract + `--trace` + `--trace-profile`, verified at **90 / 90 exact parity** vs Zig `/tmp/bins/guillotine-compare` on Cloudflare.
4. Aggressive Lean 4 optimization (Perceus linear in-place mutation, `UInt64` unboxed paths, bytecode fusion, `-O3`, checking emitted C!) + `BENCHMARKS.md` + `README.md` pushed to `main` via `jj`.
