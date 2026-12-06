# guillotine-lean

**guillotine-lean passes all 66,652 official Ethereum state tests in EEST `tests@v21.0.3` from Frontier through Osaka**, in adaptive mode, forced Tier 0 and forced Tier 1. Its primary purpose is to serve as an experimental cross-language testbed for improving the [official Zig Guillotine EVM](https://github.com/evmts/guillotine). The project is MIT-licensed, and anyone is welcome to fork it.

The native interpreter is written in Lean 4.35.0. Cold frames validate JUMPDESTs on demand. Tier 1 compiles an opcode schedule with fused handlers. The Lean implementation owns the four-limb word type, memory, accounts, storage, access lists, journal and bytecode analysis. Heavy cryptographic precompiles use C bindings.

## Verification

Run the unit tests and proofs inside the project's Cloudflare Container. The fixture runner retrieves the pinned EEST archive inside the container and checks transaction validation, receipts when present, log hashes and post-state trie roots.

```sh
./scripts/cf_run.sh
NEED_EEST=1 ./scripts/cf_run.sh
```

| Execution mode | Passed | Failed | Cloudflare run |
| --- | ---: | ---: | --- |
| Adaptive | 66,652 | 0 | `720eff8f38b448b33b1c47d5` |
| Forced Tier 0 | 66,652 | 0 | `fa62fd918c09bc67b918cd15` |
| Forced Tier 1 | 66,652 | 0 | `dd4e54401335a10f8a5f0718` |

The EEST archive contains 10,693 fixture files. Its 16,907 Amsterdam entries are outside the Frontier–Osaka interval and reported separately.

## Benchmarks and traces

The benchmark CLI matched the Zig reference on success, gas used and output bytes for all 45 workloads in both modes. Warm runs reuse code schedules. Cold runs start with a fresh adaptive frame. See [BENCHMARKS.md](BENCHMARKS.md) for the timing protocol and measured results.

```sh
NEED_BENCH=1 ./scripts/cf_run.sh
NEED_BENCH=1 ./scripts/cf_run.sh 'lake exe guillotine-lean-bench --workload /tmp/workloads/factorial.json --mode cold --trace -'
NEED_BENCH=1 ./scripts/cf_run.sh 'lake exe guillotine-lean-bench --workload /tmp/workloads/factorial.json --mode warm --trace-profile -'
```

`--trace` emits one pre-execution NDJSON record per logical opcode across call frames, followed by a transaction summary. `--trace-profile` times the ordinary interpreter and collects opcode, trigram, dispatch and fusion counts in a separate replay. Both flags also accept a container file path.

## Proofs

The Lean kernel checks that four-limb addition and subtraction agree with arithmetic modulo 2²⁵⁶, that successful result pushes respect the 1,024-word limit and deduct their gas charge, and that the lazy JUMPDEST checker accepts exactly in-bounds instructions at decoder boundaries. See [word arithmetic](Guillotine/U256.lean) and [interpreter invariants](Guillotine/Proofs.lean).
