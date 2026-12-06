# guillotine-lean

**guillotine-lean passes all 66,652 official Ethereum state tests in EEST `tests@v21.0.3` from Frontier through Osaka**, in adaptive mode, forced Tier 0, forced Tier 1 and the single-opcode reference mode. Its primary purpose is to serve as an experimental cross-language testbed for improving the [official Zig Guillotine EVM](https://github.com/evmts/guillotine). The project is MIT-licensed, and anyone is welcome to fork it.

The native interpreter is written in Lean 4.35.0. One tail-recursive loop keeps the program counter, gas and the top stack word in machine registers and mutates an unboxed stack slab, memory and a per-byte tag table in place. Cold frames prove each JUMPDEST locally on first arrival and compile a region of fused handlers on its third arrival. The Lean implementation owns the four-limb word type, memory, accounts, storage, access lists, journal and bytecode analysis. Heavy cryptographic precompiles use C bindings.

## Verification

Run the unit tests and proofs inside the project's Cloudflare Container. The fixture runner retrieves the pinned EEST archive inside the container and checks transaction validation, receipts when present, log hashes and post-state trie roots.

```sh
./scripts/cf_run.sh
NEED_EEST=1 ./scripts/cf_run.sh
```

| Execution mode | Passed | Failed | Cloudflare run |
| --- | ---: | ---: | --- |
| Adaptive | 66,652 | 0 | `feaff4a1373c4157d53f7d37` |
| Forced Tier 0 | 66,652 | 0 | `feaff4a1373c4157d53f7d37` |
| Forced Tier 1 | 66,652 | 0 | `feaff4a1373c4157d53f7d37` |
| Reference | 66,652 | 0 | `feaff4a1373c4157d53f7d37` |

Tier 0 runs the batched loop without fusion. Tier 1 compiles the whole contract before its first instruction. Reference executes one opcode per step through the handlers that also produce traces.

The EEST archive contains 10,693 fixture files. Its 16,907 Amsterdam entries are outside the Frontier–Osaka interval and reported separately.

## Benchmarks and traces

The benchmark CLI matched the Zig reference on success, gas used and output bytes for all 45 workloads in both modes, at 0.199× Zig's speed warm and 0.147× cold. Warm runs reuse complete tag tables. Cold runs start with a fresh adaptive frame. See [BENCHMARKS.md](BENCHMARKS.md) for the timing protocol and measured results, and [PERF_REVIEW.md](PERF_REVIEW.md) for the bottleneck analysis.

```sh
NEED_BENCH=1 ./scripts/cf_run.sh
NEED_BENCH=1 ./scripts/cf_run.sh 'lake exe guillotine-lean-bench --workload /tmp/workloads/factorial.json --mode cold --trace -'
NEED_BENCH=1 ./scripts/cf_run.sh 'lake exe guillotine-lean-bench --workload /tmp/workloads/factorial.json --mode warm --trace-profile -'
```

`--trace` emits one pre-execution NDJSON record per logical opcode across call frames, followed by a transaction summary. `--trace-profile` times the ordinary interpreter and collects opcode, trigram, dispatch and fusion counts in a separate replay. Both flags also accept a container file path.

## Proofs

The Lean kernel checks these properties, and `scripts/check_proofs.sh` fails the build on `sorry`, on any axiom beyond `propext`, `Classical.choice` and `Quot.sound`, and on `unsafe` or `implemented_by` escape hatches:

- Four-limb addition and subtraction agree with arithmetic modulo 2²⁵⁶ ([word arithmetic](Guillotine/U256.lean)).
- The lazy JUMPDEST checker accepts exactly in-bounds instructions at decoder boundaries. This covers the machine-word 32-byte window and the anchored local proof ([analysis](Guillotine/Analysis.lean), [interpreter invariants](Guillotine/Proofs.lean)).
- One unsigned range check justifies every unchecked stack, memory and code access in the loop ([index bounds](Guillotine/Unchecked.lean), [stack](Guillotine/Stack.lean)).
- Successful result pushes respect the 1,024-word limit and deduct their gas charge.

The theorems do not yet cover the fused handlers or the tag table's contents. The state tests in four modes and differential unit tests check those.
