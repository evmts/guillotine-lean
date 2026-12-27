# Benchmarks

Cloudflare job `feaff4a1373c4157d53f7d37` matched Zig on **90/90 executions** across 45 workloads and measured Lean at **0.199× Zig's speed warm** and **0.147× cold**. The previous release measured 0.0997× warm and 0.0529× cold. The 0.25× goal of the performance audit was not reached. [PERF_REVIEW.md](PERF_REVIEW.md) explains what changed and what still costs the most.

## Before and after in one container

Cloudflare job `4c408b72571a9700587fed60` ran three binaries on each workload in turn: Zig, the previous Lean release (commit `06ad271`) and the current Lean build. Each engine performed two warmups and five timed samples per mode. Ratios are Zig's median divided by Lean's median. All 90 current-build executions matched Zig on success, gas used and output bytes.

```
                       before    after    median per-workload speedup
warm median vs Zig     0.116x    0.200x   1.51x
cold median vs Zig     0.056x    0.161x   2.70x
workloads at 0.25x+    8 / 8     13 / 13  (warm / cold, of 45)
```

| Workload | Warm Zig (µs) | Warm before (µs) | Warm after (µs) | Warm ratio | Warm speedup | Cold Zig (µs) | Cold before (µs) | Cold after (µs) | Cold ratio | Cold speedup |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `aggregation_router_v6` | 127.14 | 1,343.46 | 835.72 | 0.1521× | 1.61× | 254.27 | 17,313.12 | 1,774.83 | 0.1433× | 9.75× |
| `airdrop` | 0.95 | 5.15 | 3.84 | 0.2474× | 1.34× | 1.09 | 10.48 | 22.43 | 0.0486× | 0.47× |
| `balancer_vault` | 31.06 | 260.84 | 152.66 | 0.2035× | 1.71× | 72.67 | 4,547.28 | 792.13 | 0.0917× | 5.74× |
| `bswap64` | 0.86 | 6.57 | 3.75 | 0.2293× | 1.75× | 1.16 | 37.41 | 5.32 | 0.2180× | 7.03× |
| `bswap64_opt` | 0.91 | 7.84 | 3.65 | 0.2493× | 2.15× | 1.17 | 30.51 | 6.92 | 0.1691× | 4.41× |
| `burntpix` | 27,105.65 | 416,887.30 | 148,266.21 | 0.1828× | 2.81× | 29,887.92 | 420,908.67 | 147,743.25 | 0.2023× | 2.85× |
| `cold_large_contract` | 0.46 | 1.27 | 1.16 | 0.3966× | 1.09× | 0.59 | 1.52 | 1.54 | 0.3831× | 0.99× |
| `counter` | 0.80 | 6.77 | 2.67 | 0.2995× | 2.53× | 1.85 | 25.40 | 2.93 | 0.6314× | 8.67× |
| `curve_3pool` | 9.76 | 221.57 | 133.10 | 0.0733× | 1.66× | 19.99 | 1,191.53 | 178.71 | 0.1119× | 6.67× |
| `curve_stableswap` | 37.67 | 651.35 | 447.95 | 0.0841× | 1.45× | 52.39 | 929.37 | 635.61 | 0.0824× | 1.46× |
| `curve_tricrypto2` | 22.89 | 638.22 | 479.49 | 0.0477× | 1.33× | 70.36 | 6,390.70 | 861.99 | 0.0816× | 7.41× |
| `deep_call_revert` | 14.69 | 161.95 | 208.12 | 0.0706× | 0.78× | 113.43 | 212.74 | 172.18 | 0.6588× | 1.24× |
| `entry_point_v0_7` | 141.23 | 811.47 | 622.70 | 0.2268× | 1.30× | 206.10 | 5,674.31 | 904.07 | 0.2280× | 6.28× |
| `erc20_transfer` | 5,228.90 | 96,285.54 | 58,229.70 | 0.0898× | 1.65× | 6,101.42 | 100,734.45 | 56,422.22 | 0.1081× | 1.79× |
| `factorial` | 13.44 | 269.78 | 73.94 | 0.1818× | 3.65× | 19.72 | 245.95 | 75.73 | 0.2604× | 3.25× |
| `fiat_token` | 1.03 | 3.81 | 2.64 | 0.3902× | 1.44× | 0.98 | 21.80 | 10.17 | 0.0964× | 2.14× |
| `fibonacci` | 16.16 | 135.48 | 92.39 | 0.1749× | 1.47× | 15.95 | 145.51 | 96.56 | 0.1652× | 1.51× |
| `hash_10k` | 3,097.63 | 28,067.62 | 9,219.81 | 0.3360× | 3.04× | 3,674.45 | 26,914.88 | 9,297.83 | 0.3952× | 2.89× |
| `loop_arithmetic` | 51.22 | 610.34 | 367.33 | 0.1394× | 1.66× | 62.48 | 632.58 | 349.47 | 0.1788× | 1.81× |
| `loop_create2_deploy` | 62.67 | 314.98 | 310.25 | 0.2020× | 1.02× | 63.82 | 341.14 | 300.40 | 0.2124× | 1.14× |
| `loop_keccak_unique` | 664.46 | 4,180.10 | 1,368.24 | 0.4856× | 3.06× | 578.42 | 4,197.66 | 1,390.83 | 0.4159× | 3.02× |
| `loop_memory` | 47.48 | 866.57 | 376.32 | 0.1262× | 2.30× | 39.47 | 934.59 | 476.52 | 0.0828× | 1.96× |
| `loop_staticcall` | 24.87 | 711.64 | 613.40 | 0.0405× | 1.16× | 26.22 | 645.05 | 680.67 | 0.0385× | 0.95× |
| `loop_storage` | 24.25 | 703.78 | 448.99 | 0.0540× | 1.57× | 46.21 | 776.76 | 404.47 | 0.1142× | 1.92× |
| `loop_transient_storage` | 81.54 | 1,150.02 | 1,280.28 | 0.0637× | 0.90× | 83.24 | 1,499.00 | 1,309.31 | 0.0636× | 1.14× |
| `onchain_lm_v2` | 142,234.22 | 2,971,462.88 | 711,514.70 | 0.1999× | 4.18× | 150,076.04 | 2,875,976.74 | 719,371.04 | 0.2086× | 4.00× |
| `precompile_bls12_381` | 3.41 | 4.61 | 4.64 | 0.7349× | 0.99× | 3.44 | 4.61 | 6.05 | 0.5685× | 0.76× |
| `precompile_bn254_pairing` | 529.50 | 810.25 | 791.62 | 0.6689× | 1.02× | 556.04 | 774.90 | 872.28 | 0.6375× | 0.89× |
| `precompile_ecrecover` | 28.02 | 37.55 | 37.53 | 0.7466× | 1.00× | 28.04 | 40.34 | 59.45 | 0.4716× | 0.68× |
| `precompile_kzg` | 875.66 | 1,291.86 | 1,313.43 | 0.6667× | 0.98× | 919.12 | 1,282.16 | 1,272.56 | 0.7223× | 1.01× |
| `precompile_modexp` | 1,231.14 | 1,324.63 | 1,484.58 | 0.8293× | 0.89× | 1,201.11 | 1,293.01 | 1,346.77 | 0.8918× | 0.96× |
| `precompile_p256verify` | 53.72 | 60.09 | 62.05 | 0.8658× | 0.97× | 50.50 | 59.28 | 70.73 | 0.7140× | 0.84× |
| `precompile_sha256` | 1.10 | 40.60 | 1.22 | 0.9016× | 33.28× | 1.22 | 33.06 | 1.20 | 1.0167× | 27.55× |
| `push0_proxy` | 0.50 | 3.21 | 5.68 | 0.0880× | 0.57× | 0.62 | 6.98 | 3.66 | 0.1694× | 1.91× |
| `seaport` | 0.98 | 8.05 | 4.72 | 0.2076× | 1.71× | 1.23 | 22.11 | 7.62 | 0.1613× | 2.90× |
| `snailtracer` | 32,571.07 | 572,226.32 | 319,630.32 | 0.1019× | 1.79× | 40,624.76 | 555,327.50 | 310,415.97 | 0.1309× | 1.79× |
| `succinct_staking` | 8.79 | 61.45 | 39.33 | 0.2235× | 1.56× | 17.21 | 2,565.54 | 154.46 | 0.1114× | 16.61× |
| `uniswap_v2_pair` | 0.70 | 5.11 | 5.22 | 0.1341× | 0.98× | 1.09 | 21.17 | 8.13 | 0.1341× | 2.60× |
| `uniswap_v3_pool` | 8.07 | 213.89 | 170.97 | 0.0472× | 1.25× | 16.47 | 1,361.79 | 233.45 | 0.0706× | 5.83× |
| `uniswap_v4_pool_manager` | 7.07 | 68.31 | 34.56 | 0.2046× | 1.98× | 7.55 | 939.24 | 66.77 | 0.1131× | 14.07× |
| `univ2_router` | 1.42 | 7.03 | 4.65 | 0.3054× | 1.51× | 1.55 | 862.83 | 20.42 | 0.0759× | 42.25× |
| `universal_router` | 33.82 | 360.97 | 217.05 | 0.1558× | 1.66× | 71.41 | 4,707.38 | 470.15 | 0.1519× | 10.01× |
| `usdc_proxy` | 0.69 | 12.94 | 11.32 | 0.0610× | 1.14× | 1.18 | 89.24 | 33.09 | 0.0357× | 2.70× |
| `usdt` | 5.47 | 36.99 | 38.02 | 0.1439× | 0.97× | 3.96 | 352.83 | 28.38 | 0.1395× | 12.43× |
| `weth` | 2.89 | 25.29 | 15.03 | 0.1923× | 1.68× | 2.52 | 86.63 | 18.49 | 0.1363× | 4.69× |

Container hosts differ in speed by up to 2×, so absolute microseconds are comparable only within one job. The largest gains are `precompile_sha256` (33× warm) and cold `univ2_router` (42×).

A speedup below 1.00× means the current median took longer. These are the measured slowdowns, ordered from largest to smallest. Five samples per mode cannot establish whether small differences are repeatable.

- **Warm (9)** `push0_proxy` (0.57×), `deep_call_revert` (0.78×), `precompile_modexp` (0.89×), `loop_transient_storage` (0.90×), `precompile_p256verify` (0.97×), `usdt` (0.97×), `precompile_kzg` (0.98×), `uniswap_v2_pair` (0.98×), `precompile_bls12_381` (0.99×).
- **Cold (8)** `airdrop` (0.47×), `precompile_ecrecover` (0.68×), `precompile_bls12_381` (0.76×), `precompile_p256verify` (0.84×), `precompile_bn254_pairing` (0.89×), `loop_staticcall` (0.95×), `precompile_modexp` (0.96×), `cold_large_contract` (0.99×).

## Instruction counts

Callgrind counts executed instructions, which removes host variation. Cloudflare job `700b5cb7177a450099fd6928` profiled ten timed samples of each binary.

| Workload | Before (instructions per sample) | After | Reduction |
| --- | ---: | ---: | ---: |
| `factorial` warm | 3,942,165 | 1,526,848 | 2.6× |
| `loop_memory` warm | 13,158,791 | 6,162,262 | 2.1× |
| `loop_storage` warm | 9,751,198 | 5,433,778 | 1.8× |
| `loop_staticcall` warm | 7,647,278 | 7,256,025 | 1.05× |
| `univ2_router` cold | 11,229,878 | 383,829 | 29× |

## Trace comparison

Cloudflare job `feaff4a1373c4157d53f7d37` compared the `factorial` workload to the C++ fleet leader. All 18,018 steps agreed on opcode, PC, pre-step gas, depth, stack, memory size and refund. At step 18,014, C++ reported the static MSTORE cost of 3. Lean reported the total cost of 6 including memory expansion, as confirmed by the next step's gas. The warm profiles had identical logical opcode and trigram counts. C++ used 11,014 dispatches and Lean used 12,015. The same job verified that opcode 0x44 reads and reports DIFFICULTY in London and PREVRANDAO in Paris for both traces and profiles.

Profile counters come from a replay through the single-opcode handlers. A fusion is counted when every one of its opcodes succeeds without growing memory, which is the condition under which the batched loop executes it as one dispatch.

## Reproduction

The benchmark suite, the Zig reference binary and the C++ leader binary are fetched inside the Cloudflare container. Warm executions preload a complete tag table for each contract. Cold executions start with no table, prove jump targets on first arrival and compile a region on its third arrival. An untimed execution initializes process-wide cryptographic tables. Each timed sample starts from the same transaction state.

```sh
NEED_EEST=1 NEED_BENCH=1 ./scripts/cf_run.sh
NEED_BENCH=1 ./scripts/cf_run.sh 'lake build guillotine-lean-bench && python3 scripts/parity.py --warmup 1 --samples 3'
NEED_BENCH=1 ./scripts/cf_run.sh 'lake build guillotine-lean-bench && apt-get install -y -qq valgrind && scripts/prof.sh factorial warm 10'
```

The before-and-after table needs the previous release's binary, which `scripts/cf_run.sh` exposes as `$BASE_URL`:

```sh
NEED_BENCH=1 ./scripts/cf_run.sh 'lake build guillotine-lean-bench && curl -fsS "$BASE_URL" | zstd -dcq > /tmp/base-bench && chmod +x /tmp/base-bench && python3 scripts/ab.py all 5'
```
