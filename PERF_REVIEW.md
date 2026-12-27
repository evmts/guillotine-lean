# Performance review

The audit raised warm speed 1.7× and cold speed 2.9× against the previous release, and it missed the 0.25× target in both modes. Warm moved from 0.116× to 0.200× and cold from 0.056× to 0.161× in one container that ran the old binary, the new binary and Zig side by side (Cloudflare job `4c408b72571a9700587fed60`). All 66,652 state tests pass in four execution modes, parity is 90/90, and every theorem depends only on Lean's three standard axioms.

The interpreter, the word type, state, journal, memory, Keccak and the bytecode analyzer remain Lean. The only new native code is one line that routes precompile `0x02` to OpenSSL's SHA-256, and a ten-line header described under finding 2.

## Method

Every number comes from a Cloudflare container. Three tools produced the evidence:

- The C that `leanc` receives, `.lake/build/ir/Guillotine/Hot.c`, read before and after each change.
- `objdump -dr` of the compiled loop, to count call sites and indirect jumps.
- `valgrind --tool=callgrind`, which counts executed instructions (Ir) exactly and is immune to the 2× host-speed variation between containers. `scripts/prof.sh`, `scripts/hotpath.py` and `scripts/slowops.py` reproduce the measurements.

```
Instructions per timed sample (job 700b5cb7177a450099fd6928)

workload              before         after     change
factorial warm     3,942,165     1,526,848      2.6x fewer
loop_memory warm  13,158,791     6,162,262      2.1x fewer
loop_storage warm  9,751,198     5,433,778      1.8x fewer
loop_staticcall    7,647,278     7,256,025      1.05x fewer
univ2_router cold 11,229,878       383,829     29x  fewer
```

## Findings

### 1. The baseline loop allocated and called through a closure on every opcode

The baseline `Hot.c` shows, for one binary opcode: `lp_guillotine_Guillotine_U256_binary_x3f` returning an `Option` of a closure, `lean_apply_2` on it, `lean_alloc_ctor(0, 0, 32)` for the boxed result, then `lean_array_pop` and `lean_array_set`. Stack indices were natural numbers, so each access ran `lean_nat_sub` and `lean_nat_dec_lt`.

Fix: `Guillotine/Hot.lean` is rewritten. The program counter, gas, fuel, stack size and the four limbs of the top stack word are `UInt64` parameters of one tail-recursive function. Each opcode is its own match arm with the word operation inlined. The stack is an unboxed slab (`Guillotine/Stack.lean`).

### 2. Lean has no unboxed 64-bit array, and its bit casts are out-of-line calls

`Array UInt64` boxes every element. The only unboxed 64-bit container in Lean 4.35 is `FloatArray`, read and written through `Float.toBits` and `Float.ofBits`. `lean.h` lines 3316 and 3317 declare both as exported functions, so every limb access was a call into the runtime.

Fix: `native/float_bits.h` defines the two casts as `static inline` and is passed to `leanc` with `-include`. It contains no interpreter logic and adds no `@[extern]`. A unit test pushes NaN-shaped limbs through the stack and through all four execution modes and checks them bit for bit. **This is a judgment call against the letter of the "C only for precompiles" rule. Removing the header keeps the build correct and makes each limb access a call.**

### 3. Natural-number indices dominated the first rewrite

With `get!` and `set!` on natural-number indices, the disassembled loop had 210 call sites of `lean_big_uint64_to_nat`, 152 of `lean_nat_big_add`, 440 of `lean_dec_ref_cold` and 44 out-of-line calls to `lean_float_array_set`. Factorial improved only 1.24×.

Fix: `Guillotine/Unchecked.lean` proves that one unsigned comparison against an array's machine-word size justifies `uget` and `uset`, and that one range check covers a whole window of bytes or limbs. Stack words, memory loads, code bytes and tag bytes now index with machine words and no natural-number arithmetic. The loop's assembly fell from 29,986 lines to 16,014.

### 4. Structures that cross a branch are heap-allocated

Per-instruction counts on factorial showed two `lean_alloc_small_object_core` calls, one `lean_free_object` and one `lean_dec_ref_cold` per loop iteration. The cause was `U256` values bound before a `match` or returned from a function with internal branches (`U256.mul`, the shifts). Lean passes a structure through a join point as a boxed object.

Fix: no `U256` crosses a branch in the loop. Shifts, `BYTE` and `SIGNEXTEND` select each limb with scalar conditionals. Multiplication tests operand width at the call site. Division, `ADDMOD`, `MULMOD`, `EXP` and the signed operations still allocate, because they are calls that take and return boxed words.

### 5. Literals of 2^32 or more were rebuilt from decimal strings on every batch

`Hot.run` contained `lean_cstr_to_nat("4294967296")` and `lean_cstr_to_nat("4611686018427387904")` inline. In `loop_memory` they cost 17.7 M of 69 M instructions.

Fix: the guards use shifts, and the one large bound the analyzer needs is a named constant that is initialised once.

### 6. Cold start: whole-contract work on promotion and on unlucky jump targets

The baseline compiled the entire contract with natural-number arithmetic after three back edges. Its lazy JUMPDEST check also fell back to decoding from offset zero whenever any of the 32 preceding bytes looked like a PUSH that could reach the target, which immediate data does routinely. `univ2_router` took 863 µs cold against 7 µs warm.

Fixes, all in `Guillotine/Analysis.lean`:

- **One tag byte per code byte**, zero-filled at the first taken jump. A JUMPDEST byte records "proven", "compiled" and a two-bit arrival count. Any other instruction start holds a fusion identifier.
- **Per-region compilation on the third arrival.** `compileFrom` decodes forward from the proven target to the next unconditional exit, writes fusion identifiers and marks every JUMPDEST it passes. The loop runs unfused bytecode at the same speed, so a frame that never revisits a target never compiles.
- **Anchored local proof.** When the window at the target is not clear, `anchor` searches up to 96 bytes backward for an offset whose window is clear and decodes forward from there.
- **Machine-word window.** `windowLoop` tests the 32 bytes with `UInt8` comparisons. Before this, `arrive` consumed 2.04 M of the 2.57 M instructions in ten cold `univ2_router` samples.

Cold `univ2_router` is 42× faster, `succinct_staking` 17×, `aggregation_router_v6` 10×.

### 7. Storage probed the hash table three to five times per operation

In `loop_storage`, `stepOther` took 40.8 M of 55.4 M instructions: `isWarmSlot` 16.4 M, `warmSlot` 9.6 M, `sload` 8.2 M, and `lean::mpz::mod64` 24.9 M hashing 256-bit keys. `SSTORE` also kept the pre-access state alive for its out-of-gas path, which forced a copy of the slot array and journal on a cold write.

Fix: `State.probeSlot` finds the slot once and returns value, original, warmth and index. `State.storeAt` writes by index. `SSTORE` returns the warmed state on every path, which is equivalent because the caller rolls a failed frame back through the journal.

### 8. SHA-256 ran in Lean

Precompile `0x02` now calls OpenSSL through the existing `guillotine_precompile` binding: 40.6 µs to 1.22 µs warm, 0.90× Zig.

### 9. Fusions

The fusion set grew from twelve named fusions, six of them PUSH1 arithmetic, to fourteen identifiers that cover PUSH1 to PUSH8 operands. The census-driven ones from the fleet board are `MLOAD+PUSH+SAR`, `DUP+ADD+MLOAD`, `DUP1+SWAP2+MUL/ADD` and `DUP+DUP+LT/GT/EQ`. Solidity control flow adds `PUSH+JUMP`, `PUSH+JUMPI`, `ISZERO+PUSH+JUMPI`, and a taken jump to a compiled target consumes its `JUMPDEST`. On factorial the C++ leader uses 11,014 dispatches and Lean uses 12,015, down from 14,017.

## What still costs the most

```
factorial warm: 1,526,848 Ir / 12,034 dispatches = 127 instructions per dispatch
C and C++ ports: roughly 25
```

1. **Register spills in one 16,000-line function.** Measured before the last accessor change, the loop's stack frame was 2.6 KB, the dispatch prologue alone was 21 instructions and a single `SWAP` executed 116. Lean emits one C function with about 87 back edges, and `clang` does not keep fifteen loop-carried values in registers across it.
2. **Memory stores are 32 checked byte writes.** `ByteArray` has no wide store. Each byte write re-tests exclusivity because a byte store may alias the reference count.
3. **Storage keys are natural numbers.** One probe per operation still hashes and compares 256-bit bignums. `loop_storage` is 0.054× warm.
4. **Calls rebuild frames and convert words to bignums.** `stepCall` spends its time in `lean_nat_big_mul` and `lean_nat_big_add`. `loop_staticcall` is unchanged at 0.04×, and callgrind shows a `lean_copy_sarray` of 2.9 M instructions there, which is a remaining non-linear copy.
5. **Cold proofs still dominate small transactions.** `aggregation_router_v6` runs 845 proofs for 19,606 opcodes.

The [same-container comparison](BENCHMARKS.md#before-and-after-in-one-container) measured slower medians on 9 of 45 workloads warm and 8 of 45 cold. The largest warm slowdown was `push0_proxy` (0.57×). Cold, `airdrop` measured 0.47×, followed by `precompile_ecrecover` (0.68×) and `precompile_bls12_381` (0.76×). The causes are still open. Repeat the measurements before attributing them to a code change. For example, the 75-opcode `airdrop` took 7.8 to 22.4 µs cold across four runs, compared with 9 to 17 µs for the previous release.

## Not done

- **Unified `SlotTable` with a 64-entry memo.** Single-probe access is in. Keys and values are still natural numbers in a `Std.HashMap`.
- **`PUSH+SWAP1+DIV` with an analysis-time reciprocal.** The tag table has one byte per instruction and no room for a reciprocal.
- **One contiguous stack slab per transaction.** Each frame grows its own slab on demand.
- **Proof coverage.** [`compileFrom_tags_sound` and `arrive_sound`](Guillotine/Analysis.lean#L462-L527) preserve `TagsJumpSound` given a sound input table. Every set proven-JUMPDEST bit identifies a valid instruction boundary containing `0x5b`. The remaining gaps include initial allocation with `Bytes.zeros`, fused handler execution in `Guillotine/Hot.lean` and the full interpreter loop.

## Next action

Move `SLOAD`, `SSTORE`, `TLOAD` and `TSTORE` into the batched loop over a word-keyed open-addressed table. It removes the bignum hashing, the batch exit and the frame rebuild from the three storage workloads below 0.07× and from every Solidity transaction.
