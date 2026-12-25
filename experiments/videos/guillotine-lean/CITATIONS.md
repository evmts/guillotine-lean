# Citations

Project files are at commit `56a3ccfb99c56d65944f48622b4a1fc5d8b76321`. The commit's source archive is dated 2026-12-06 19:24:42 UTC.
Archive: <https://codeload.github.com/evmts/guillotine-lean/tar.gz/56a3ccfb99c56d65944f48622b4a1fc5d8b76321>
Web sources were read on 2026-12-25 at about 05:45 UTC.

## State

| Claim | Source |
| --- | --- |
| 66,652 state tests pass in four modes; EEST `tests@v21.0.3`, Frontier to Osaka | `README.md`, Verification. Reported by the project, not repeated |
| Median speed 0.116 to 0.200 warm, 0.056 to 0.161 cold | `BENCHMARKS.md`, before-and-after table; medians recomputed from its 45 rows |
| 9 of 45 warm workloads slower | Counted from the same table: "after" time above "before" time |
| 0.25 target missed; storage work is next | `PERF_REVIEW.md`, opening and Next action |
| 90 of 90 runs match Zig | `BENCHMARKS.md`, opening |
| Testbed for the Zig interpreter; MIT; forks welcome | `README.md`, opening |
| 73 public theorems | `README.md`, Proofs; recounted by `extract.py` |
| Zig interpreter is v0.1.1, beta | <https://raw.githubusercontent.com/evmts/guillotine/main/README.md> |
| revm 12,191,733 downloads; evm 1,815,691 | <https://crates.io/api/v1/crates/revm>, <https://crates.io/api/v1/crates/evm> |
| EVMYulLean is a Lean 4 model, "work in progress" | <https://raw.githubusercontent.com/NethermindEth/EVMYulLean/main/README.md> |
| KEVM is a model of the EVM in K | <https://raw.githubusercontent.com/runtimeverification/evm-semantics/master/README.md> |
| Stars, forks, contributors, history unavailable | `api.github.com` requests were blocked in the sandbox (HTTP 403) |
| Users and downloads unavailable | No figure or package in `README.md`, `BENCHMARKS.md` or `PERF_REVIEW.md` |

## Product

| Claim | Source |
| --- | --- |
| Four stages | `scripts/check_proofs.sh:9-20` |
| Rejected words; comments skipped | `scripts/check_lean_hygiene.py:30-61`, `:79-120` |
| Output and exit codes | `data/transcript.json`, recorded 2026-12-25 |
| Builds only in the project's containers | `AGENTS.md`, Hard Rules, item 1 |
| `cfbox` is outside the repository | `scripts/cf_run.sh:6` |

## Engineering

| Claim | Source |
| --- | --- |
| Test bytes and expected results | `Tests.lean:26`, `:31-34` |
| Call path | `Tests.lean:16-20`; `GuillotineSpec/Evm.lean:304`, `:345-364`, `:448-460`; `Guillotine/Hot.lean:420` |
| Landing check and tag byte | `Guillotine/Analysis.lean:42-44`, `:132-133`, `:227-233`, `:256-259`, `:359-372` |
| Gas costs 3, 8, 1 | `Guillotine/Hot.lean:358-361`, `:376`, `:395` |
| Tier 1 fusion and its gas check | `Guillotine/Hot.lean:83-90`, `:125-130`; `Guillotine/Analysis.lean:287`, `:343-345` |
| Theorem on jumps | `Guillotine/Proofs.lean:241-246` |
| Fused handlers and the full loop are not proved | `README.md`, last paragraph |
