# Benchmarks

Cloudflare job `f02cb398cebe59ec2a4ccc2f` matched Zig on **90/90 executions** across 45 workloads. Lean measured **0.0997× Zig's speed warm** and **0.0529× cold**. Lean was faster on 0/45 warm workloads and 1/45 cold workloads.

## Native interpreter compared with Zig

One worker ran one workload and engine at a time on the same four-vCPU Cloudflare container. Each engine performed one warmup and three timed samples. For each workload, speed relative to Zig is Zig's median duration divided by Lean's median duration. The headline takes the median of those 45 ratios per mode. The runner checks success, exact gas used and every output byte.

| Workload | Warm Zig (µs) | Warm Lean (µs) | Warm ratio | Cold Zig (µs) | Cold Lean (µs) | Cold ratio |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `aggregation_router_v6` | 156.71 | 2,142.12 | 0.0732× | 444.95 | 26,704.82 | 0.0167× |
| `airdrop` | 1.64 | 8.60 | 0.1907× | 1.15 | 11.15 | 0.1031× |
| `balancer_vault` | 42.29 | 424.24 | 0.0997× | 97.45 | 4,968.75 | 0.0196× |
| `bswap64` | 2.33 | 10.68 | 0.2182× | 1.39 | 38.34 | 0.0363× |
| `bswap64_opt` | 1.28 | 6.54 | 0.1957× | 2.01 | 49.15 | 0.0409× |
| `burntpix` | 34,500.27 | 560,489.93 | 0.0616× | 33,069.05 | 558,834.27 | 0.0592× |
| `cold_large_contract` | 0.49 | 1.76 | 0.2784× | 0.68 | 1.77 | 0.3842× |
| `counter` | 1.44 | 4.37 | 0.3295× | 1.77 | 19.77 | 0.0895× |
| `curve_3pool` | 15.96 | 264.34 | 0.0604× | 24.19 | 1,775.22 | 0.0136× |
| `curve_stableswap` | 52.96 | 996.39 | 0.0532× | 63.65 | 1,204.21 | 0.0529× |
| `curve_tricrypto2` | 29.28 | 908.38 | 0.0322× | 92.45 | 7,376.90 | 0.0125× |
| `deep_call_revert` | 16.86 | 203.72 | 0.0828× | 162.14 | 367.91 | 0.4407× |
| `entry_point_v0_7` | 199.75 | 923.33 | 0.2163× | 254.92 | 7,071.57 | 0.0360× |
| `erc20_transfer` | 6,629.12 | 107,762.39 | 0.0615× | 7,365.69 | 111,500.04 | 0.0661× |
| `factorial` | 16.91 | 319.17 | 0.0530× | 20.48 | 332.42 | 0.0616× |
| `fiat_token` | 1.69 | 6.87 | 0.2460× | 0.97 | 34.94 | 0.0278× |
| `fibonacci` | 15.44 | 251.28 | 0.0614× | 16.71 | 257.10 | 0.0650× |
| `hash_10k` | 3,350.34 | 33,354.89 | 0.1004× | 4,183.10 | 37,252.61 | 0.1123× |
| `loop_arithmetic` | 66.66 | 863.22 | 0.0772× | 57.41 | 1,048.75 | 0.0547× |
| `loop_create2_deploy` | 67.73 | 391.62 | 0.1729× | 66.89 | 420.75 | 0.1590× |
| `loop_keccak_unique` | 637.82 | 6,162.68 | 0.1035× | 673.17 | 5,137.29 | 0.1310× |
| `loop_memory` | 52.46 | 1,214.64 | 0.0432× | 40.37 | 1,285.06 | 0.0314× |
| `loop_staticcall` | 35.46 | 1,050.61 | 0.0338× | 25.61 | 744.63 | 0.0344× |
| `loop_storage` | 36.81 | 911.30 | 0.0404× | 41.72 | 821.88 | 0.0508× |
| `loop_transient_storage` | 91.16 | 1,476.23 | 0.0618× | 99.14 | 1,417.48 | 0.0699× |
| `onchain_lm_v2` | 191,495.33 | 4,053,526.81 | 0.0472× | 213,291.54 | 4,103,733.08 | 0.0520× |
| `precompile_bls12_381` | 3.48 | 4.91 | 0.7088× | 4.96 | 4.81 | 1.0312× |
| `precompile_bn254_pairing` | 614.09 | 1,009.94 | 0.6080× | 696.57 | 980.67 | 0.7103× |
| `precompile_ecrecover` | 37.36 | 48.62 | 0.7684× | 35.30 | 46.47 | 0.7596× |
| `precompile_kzg` | 1,050.78 | 1,285.24 | 0.8176× | 881.96 | 1,304.35 | 0.6762× |
| `precompile_modexp` | 1,479.50 | 1,722.74 | 0.8588× | 1,311.13 | 1,422.30 | 0.9218× |
| `precompile_p256verify` | 65.97 | 72.45 | 0.9106× | 50.59 | 67.36 | 0.7510× |
| `precompile_sha256` | 1.23 | 45.63 | 0.0270× | 1.38 | 43.88 | 0.0314× |
| `push0_proxy` | 1.06 | 3.85 | 0.2753× | 0.64 | 7.36 | 0.0870× |
| `seaport` | 2.29 | 11.31 | 0.2025× | 1.39 | 23.97 | 0.0580× |
| `snailtracer` | 34,656.26 | 778,546.84 | 0.0445× | 56,522.68 | 746,930.36 | 0.0757× |
| `succinct_staking` | 10.39 | 75.84 | 0.1370× | 17.41 | 3,240.89 | 0.0054× |
| `uniswap_v2_pair` | 1.77 | 5.26 | 0.3365× | 1.19 | 35.19 | 0.0338× |
| `uniswap_v3_pool` | 13.06 | 331.60 | 0.0394× | 14.83 | 1,371.21 | 0.0108× |
| `uniswap_v4_pool_manager` | 7.39 | 88.94 | 0.0831× | 11.70 | 1,470.14 | 0.0080× |
| `univ2_router` | 1.36 | 7.92 | 0.1717× | 2.67 | 1,101.60 | 0.0024× |
| `universal_router` | 46.25 | 553.24 | 0.0836× | 120.11 | 5,369.90 | 0.0224× |
| `usdc_proxy` | 1.45 | 8.67 | 0.1672× | 2.24 | 112.78 | 0.0199× |
| `usdt` | 5.45 | 65.88 | 0.0827× | 4.09 | 598.20 | 0.0068× |
| `weth` | 3.44 | 39.41 | 0.0873× | 2.65 | 174.65 | 0.0152× |

## Hot-loop measurements

The earlier serial run in Cloudflare job `9f9964bf4369d0384f069032` used the narrow-word conversion paths and preceded the batched native dispatch loop and three-opcode fusions. Both jobs used one worker, one warmup and three samples. They ran in separate containers, so these timings include between-run variation. The warm medians below illustrate the workloads most affected by the dispatch changes.

| Workload | Earlier Lean (ms) | Final Lean (ms) | Speedup |
| --- | ---: | ---: | ---: |
| factorial | 3.460 | 0.319 | 10.84× |
| fibonacci | 3.489 | 0.251 | 13.89× |
| loop_arithmetic | 23.356 | 0.863 | 27.06× |
| loop_memory | 14.905 | 1.215 | 12.27× |
| onchain_lm_v2 | 31,796.057 | 4,053.527 | 7.84× |

## Word arithmetic

Cloudflare job `5ac754a1a456f600ab1fc42e` measured the effect of handling narrow operands directly in four-limb arithmetic. The change accelerates conversion between EVM words and Lean naturals used for memory offsets and loop counters, multiplication of two single-limb words and wide division by one. Lean proves the representation, modular addition and modular subtraction properties for the optimized word type.

Both binaries were built from the same source snapshot except for the word implementation. For each workload and mode the runner alternated the binaries' execution order across four rounds. Each invocation ran two warmups and seven timed samples. The table reports the median of the four per-round medians. All results agreed on success, gas and output.

| Workload | Warm before (µs) | Warm after (µs) | Warm speedup | Cold before (µs) | Cold after (µs) | Cold speedup |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| factorial | 1300.39 | 1067.96 | 1.22× | 1253.68 | 1017.78 | 1.23× |
| fibonacci | 1261.68 | 1034.51 | 1.22× | 1237.34 | 974.85 | 1.27× |
| loop_arithmetic | 14582.65 | 13300.09 | 1.10× | 14728.85 | 13963.56 | 1.05× |
| loop_memory | 6021.37 | 3040.94 | 1.98× | 5892.34 | 2731.96 | 2.16× |
| loop_storage | 1864.83 | 1545.79 | 1.21× | 1893.72 | 1173.68 | 1.61× |

## Memory and Keccak

On Cloudflare, the direct big-endian load/store path reduced the mean time for an unaligned 32-byte store followed by a load from 3,573 ns to 86 ns over 100,000 pairs. The test compared 17,028 ordinary offsets and four oversized word offsets with the previous implementation. The generated C for the store uses the four native word limbs and 32 byte-array writes. Run `5666b8d775a127e4ce4a07e7` measured the pair, and run `388f330a17b976f34fa9460e` inspected the generated C.

Keccak's fixed-width paths reduced the isolated 32-byte hash from 68,451 ns to 1,143 ns and the 64-byte hash from 65,266 ns to 1,137 ns. Differential checks compared every input length from zero through 449 bytes. The generated round uses native 64-bit lanes and a Lean reference-count uniqueness check that permits in-place reuse. Cloudflare run `76c5e6b084d9d39838789b5b` measured the hashes.

## Trace comparison

Cloudflare job `39dcad554053e7e0d73d7d6b` compared the actual `factorial` workload to the C++ fleet leader. All 18,018 steps agreed on opcode, PC, pre-step gas, depth, stack, memory size and refund. At step 18,014, C++ reported the static MSTORE cost of 3. Lean reported the total cost of 6 including memory expansion, as confirmed by the next step's gas. The warm profiles had identical logical opcode and trigram counts. C++ used 11,014 dispatches and Lean used 14,017. The same job verified that opcode 0x44 reads and reports DIFFICULTY in London and PREVRANDAO in Paris for both traces and profiles.

## Reproduction

The benchmark suite and Zig reference binary are fetched inside the Cloudflare container. Warm executions preload schedules for contract code. Cold executions start with empty schedule caches and may promote within the transaction. An untimed execution initializes process-wide cryptographic tables. Each timed sample starts from the same transaction state. Profiling measures the uninstrumented run, then replays the workload with counters.

```sh
NEED_BENCH=1 ./scripts/cf_run.sh 'lake build guillotine-lean-bench && python3 scripts/parity.py --warmup 1 --samples 3'
NEED_BENCH=1 ./scripts/cf_run.sh 'lake build guillotine-lean-bench && python3 scripts/parity_trace.py'
```
