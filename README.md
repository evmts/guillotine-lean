# guillotine-lean

**guillotine-lean passes all 66,652 official Ethereum state tests in EEST `tests@v21.0.3` from Frontier through Osaka**, in adaptive mode, forced Tier 0, forced Tier 1 and the single-opcode reference mode. Its primary purpose is to serve as an experimental cross-language testbed for improving the [official Zig Guillotine EVM](https://github.com/evmts/guillotine). The project is MIT-licensed, and anyone is welcome to fork it.

The native interpreter is written in Lean 4.35.0. One tail-recursive loop keeps the program counter, gas and the top stack word in machine registers and mutates an unboxed stack slab, memory and a per-byte tag table in place. Cold frames prove each JUMPDEST locally on first arrival and compile a region of fused handlers on its third arrival. The Lean implementation owns the four-limb word type, memory, accounts, storage, access lists, journal and bytecode analysis. Heavy cryptographic precompiles use C bindings.

## Verification

Run the unit tests and proofs inside the project's Cloudflare Container. The fixture runner retrieves the pinned EEST archive inside the container and checks transaction validation, receipts when present, log hashes and post-state trie roots.

```sh
./scripts/cf_run.sh
NEED_EEST=1 ./scripts/cf_run.sh
```

The unit runner replays three 4,096-step stack traces. Each fills all 1,024
slots, shrinks to zero, regrows, then mixes full-width writes, pushes and
shrinks. After each operation it compares the live words and first hidden
read with an independent array. A failure prints the seed and step. Rerun
`./scripts/cf_run.sh` to replay the same traces.

[Stack.lean](Guillotine/Stack.lean) proves the exact read after a shrink,
the absence of offset wrap at legal indices and separation of the four-limb
slots. It also proves that setting one word leaves every other read unchanged,
including when the slab is too short to accept the write. The proof covers
the four in-place limb updates without assuming that floating-point conversion
preserves bits. The native tests replace each of the 1,024 slots with a word
containing unusual floating-point bit patterns while retaining the original
stack. They execute DUP1 through DUP16 and SWAP1 through SWAP16 in all four
modes, checking every returned word, exact gas, underflow and capacity.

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
NEED_BENCH=1 ./scripts/cf_run.sh 'lake exe guillotine-lean-bench --workload /tmp/workloads/factorial.json --trace-eip3155 -'
NEED_BENCH=1 ./scripts/cf_run.sh 'lake exe guillotine-lean-bench --workload /tmp/workloads/factorial.json --mode warm --trace-profile -'
```

Choose one trace flag and give it a container file path or `-` for stdout. Both step formats emit one pre-execution NDJSON record per logical opcode across call frames, followed by a summary. CALL-family `gasCost` includes the forwarded gas before the caller gets unused gas back, including when the target resolves immediately.

- `--trace` preserves the fleet format with numeric gas fields, `step`, `tier`, and a summary containing `gas_used`, `output_hex`, and `success`.
- `--trace-eip3155` uses hexadecimal gas quantities, includes `returnData`, and ends with `stateRoot`, `gasUsed`, `output`, `pass`, and `fork`. The root reflects the benchmark message's finalized state on success and the original allocation on failure. Benchmark workloads omit signed transaction authentication, nonce advancement and fee transfers.
- `--trace-profile` times the ordinary interpreter and collects opcode, trigram, dispatch and fusion counts in a separate replay. A taken jump can consume an already compiled JUMPDEST in one dispatch. Both logical opcodes still appear in the counts.

## Proofs

The Lean 4.35.0 kernel checks the proofs under [`warningAsError := true` and 11 active linters](lakefile.lean#L7-L20). The proof gate reports the current theorem and definition counts from the same audit that enforces the axiom allowlist.

### Verified properties

| Domain | Key theorems (links to source) | What is proved |
| --- | --- | --- |
| **Four-limb `U256` arithmetic & fast paths** | [`toNat_add`](Guillotine/U256.lean#L318-L332), [`toNat_sub`](Guillotine/U256.lean#L342-L357), [`toNat_mulHigh`](Guillotine/U256.lean#L664-L753), [`toNat_mulWide`](Guillotine/U256.lean#L858-L950), [`toNat_mul`](Guillotine/U256.lean#L954-L1002), [`mul_eq_mulWide`](Guillotine/U256.lean#L1004-L1005), [`toNat_addReduced`](Guillotine/U256.lean#L1008-L1025) | Four-limb addition, subtraction, 64×64→128-bit `mulHigh`, full 256×256 `mul` (including all `fits64` fast paths), and overflow-free `addReduced` agree with arithmetic modulo 2²⁵⁶ / `n`. |
| **Bitwise, comparisons & spec equivalence** | [`toNat_bnot`](Guillotine/U256.lean#L550-L554), [`toNat_band`](Guillotine/U256.lean#L609-L622), [`toNat_bor`](Guillotine/U256.lean#L624-L637), [`toNat_bxor`](Guillotine/U256.lean#L639-L652), [`ult_iff`](Guillotine/U256.lean#L459-L493), [`slt_iff`](Guillotine/U256.lean#L503-L532), [`u256_add_eq_spec`..`u256_isZero_eq_spec`](Guillotine/Proofs.lean#L89-L178) | Runtime `U256` operations (`add`, `sub`, `mul`, `neg`, `abs`, `bnot`, `band`, `bor`, `bxor`, `ult`, `slt`, `eq`, `isZero`) match the Yellow Paper `GuillotineSpec.Word256` specification bit-for-bit. |
| **Lazy JUMPDEST & tag-table soundness** | [`scanTo_sound`](Guillotine/Analysis.lean#L20-L41), [`lazyDest_sound`](Guillotine/Analysis.lean#L235-L253), [`valid_jump_iff`](Guillotine/Proofs.lean#L79-L85), [`TagsJumpSound`](Guillotine/Analysis.lean#L378-L381), [`fusionAt_high_bit_zero`](Guillotine/Analysis.lean#L432-L435), [`compileFrom_tags_sound`](Guillotine/Analysis.lean#L464-L520), [`arrive_sound`](Guillotine/Analysis.lean#L524-L568), [`jumpTo_sound`](Guillotine/Proofs.lean#L241-L256) | `lazyDest` is both sound and complete for in-bounds instruction-boundary `0x5b` bytes (including truncated `PUSH` data); fusion IDs (`0..14`) never forge the `0x80` JUMPDEST bit; `compileFrom`, `arrive`, and `jumpTo` preserve `TagsJumpSound` and only take kernel-valid jumps. |
| **Unchecked array bounds, stack & memory** | [`toUSize_toNat_le`](Guillotine/Unchecked.lean#L7-L10), [`lt_of_lt_toUSize`](Guillotine/Unchecked.lean#L13-L14), [`window_lt`](Guillotine/Unchecked.lean#L18-L31), [`size_uset`](Guillotine/Stack.lean#L35-L38), [`size_push`..`size_toArray`](Guillotine/Stack.lean#L80-L175), [`loadWordFast_eq_loadWord`](Guillotine/Memory.lean#L122-L127), [`size_storeByte`..`size_storeLimbsU`](Guillotine/Memory.lean#L155-L169) | One unsigned range check justifies every unchecked `uget`/`uset` window in the hot loop; in-place stack and 32-byte memory stores preserve slab lengths; `loadWordFast` matches `loadWord`; oversized `CALLDATALOAD` offsets return zero. |
| **Gas, memory expansion, refunds & step invariants** | [`pushWord_invariants`](Guillotine/Proofs.lean#L8-L19), [`forwarded_le`](Guillotine/Proofs.lean#L22-L31), [`memoryCost_mono`](Guillotine/Proofs.lean#L183-L188), [`memoryExpansionGas_additive`](Guillotine/Proofs.lean#L196-L214), [`refundCap_bounds`](Guillotine/Proofs.lean#L217-L220), [`applyRefund_le_gasLimit`](Guillotine/Proofs.lean#L223-L225), [`pushResult_invariants`](Guillotine/Proofs.lean#L228-L231), [`pushConst_invariants`](Guillotine/Proofs.lean#L234-L237) | Successful result pushes respect the 1,024-word stack limit and deduct their exact gas charge; EIP-150 forwarded gas never exceeds available gas; quadratic memory expansion gas is monotone and telescopes additively; EIP-3529/pre-London refunds never exceed the counter, fraction cap, or transaction gas limit. |

### Selected proof examples

**Overflow-free modular addition (`ADDMOD` core)** — [`Guillotine/U256.lean#L1008-L1025`](Guillotine/U256.lean#L1008-L1025):

```lean
/-- Overflow-free modular addition for operands already reduced below `n`. -/
theorem toNat_addReduced {x y n : U256} (hx : x.toNat < n.toNat) (hy : y.toNat < n.toNat) :
    (addReduced x y n).toNat = (x.toNat + y.toNat) % n.toNat := by
  have hn := toNat_lt n
  unfold addReduced
  have hgap : (sub n y).toNat = n.toNat - y.toNat := by
    rw [toNat_sub]
    have : n.toNat + modulus - y.toNat = (n.toNat - y.toNat) + modulus := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  by_cases hlt : ult x (sub n y) = true
  · have hlt' := (ult_iff x (sub n y)).mp hlt
    rw [hgap] at hlt'
    simp only [hlt, ↓reduceIte, toNat_add]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · have hge : ¬ x.toNat < n.toNat - y.toNat := fun h => hlt ((ult_iff x (sub n y)).mpr (by omega))
    simp only [Bool.eq_false_iff.mpr hlt, Bool.false_eq_true, ↓reduceIte, toNat_sub, hgap]
    have hsum : x.toNat + y.toNat = (x.toNat - (n.toNat - y.toNat)) + n.toNat := by omega
    have hsub : x.toNat + modulus - (n.toNat - y.toNat) = (x.toNat - (n.toNat - y.toNat)) + modulus := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
```

**Lazy JUMPDEST soundness and completeness** — [`Guillotine/Proofs.lean#L79-L85`](Guillotine/Proofs.lean#L79-L85):

```lean
/-- Acceptance by the lazy runtime decoder exactly characterizes in-bounds
    JUMPDEST instructions, including code ending in truncated PUSH data. -/
theorem valid_jump_iff {code : Bytes} {dest : Nat} : lazyDest code dest = true ↔
    Boundary code dest ∧ dest < code.size ∧ Bytes.getZ code dest = 0x5b := by
  constructor
  · exact lazyDest_sound
  · rintro ⟨valid, bound, byte⟩
    have found := scanTo_complete (walkFromStart valid) bound byte (dest+1) (by omega)
    simp [lazyDest, byte, found]
```

**Taken-jump tag-table preservation** — [`Guillotine/Proofs.lean#L241-L256`](Guillotine/Proofs.lean#L241-L256) (backed by [`compileFrom_tags_sound`](Guillotine/Analysis.lean#L464-L520) and [`arrive_sound`](Guillotine/Analysis.lean#L524-L568)):

```lean
/-- Any taken `jumpTo` step from a sound tag table lands on a kernel-valid in-bounds
    JUMPDEST boundary and preserves `TagsJumpSound`. -/
theorem jumpTo_sound (ctx : Ctx) (fr next : Frame) (st st' : State)
    (cost dest : Nat) (rest : Stack)
    (htags : TagsJumpSound fr.code fr.tags)
    (h : jumpTo ctx fr st cost dest rest = .next next st') :
    Boundary fr.code next.pc ∧ next.pc < fr.code.size ∧ Bytes.getZ fr.code next.pc = 0x5b ∧
    next.pc = dest ∧ TagsJumpSound fr.code next.tags := by
  unfold jumpTo at h
  have ⟨hsound, hok_valid⟩ := arrive_sound (fl := fr.flags ctx.flags) (dest := dest) htags
  by_cases hok : (arrive (fr.flags ctx.flags) fr.code fr.tags dest).ok = true
  · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases h
    have ⟨hb, hlt, hop⟩ := hok_valid hok
    exact ⟨hb, hlt, hop, rfl, hsound⟩
  · have hokF : (arrive (fr.flags ctx.flags) fr.code fr.tags dest).ok = false := Bool.eq_false_iff.mpr hok
    simp only [hokF, Bool.not_false, ↓reduceIte, failWith] at h
    cases h
```

**Quadratic memory expansion telescoping** — [`Guillotine/Proofs.lean#L196-L214`](Guillotine/Proofs.lean#L196-L214):

```lean
/-- Sequential memory expansions telescope cleanly into a single expansion. -/
theorem memoryExpansionGas_additive {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    Gas.memoryExpansionGas a b + Gas.memoryExpansionGas b c = Gas.memoryExpansionGas a c := by
  unfold Gas.memoryExpansionGas
  have hwab : Gas.words a ≤ Gas.words b := by unfold Gas.words; omega
  have hwbc : Gas.words b ≤ Gas.words c := by unfold Gas.words; omega
  have hcab : Gas.memoryCost (Gas.words a) ≤ Gas.memoryCost (Gas.words b) := memoryCost_mono hwab
  have hcbc : Gas.memoryCost (Gas.words b) ≤ Gas.memoryCost (Gas.words c) := memoryCost_mono hwbc
  by_cases h1 : b ≤ a <;> by_cases h2 : c ≤ b
  · have h3 : c ≤ a := by omega
    simp only [h1, h2, h3, ↓reduceIte, Nat.add_zero]
  · have hba : b = a := by omega
    subst hba
    simp only [Nat.le_refl, h2, ↓reduceIte, Nat.zero_add]
  · have hcb : c = b := by omega
    subst hcb
    simp only [h1, Nat.le_refl, ↓reduceIte, Nat.add_zero]
  · have h3 : ¬ c ≤ a := by omega
    simp only [h1, h2, h3, ↓reduceIte]
    omega
```

### Mechanical proof enforcement

Proof standards follow the Trail of Bits [`writing-lean-proofs`](.agents/skills/writing-lean-proofs/SKILL.md) skill and are enforced mechanically by [`scripts/check_proofs.sh`](scripts/check_proofs.sh) on every Cloudflare verification run:

1. **Compiler & linter gate ([`lakefile.lean`](lakefile.lean#L7-L20))**: `warningAsError := true` plus 11 Lean 4.35 core and extra linters (`unusedVariables`, `unusedSimpArgs`, `deprecated`, `unnecessarySimpa`, `unnecessaryRwa`, `unusedRCasesPattern`, `tactic.unusedName`, `extra.unreachableTactic`, `extra.dupNamespace`, `extra.unusedDecidableInType`, `loopingSimpArgs`).
2. **Comment-aware static hygiene ([`scripts/check_lean_hygiene.py`](scripts/check_lean_hygiene.py))**: rejects `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `@[implemented_by]`, `unsafe`, `unsafeCast`, `lcProof`, unscoped `set_option`, undocumented heartbeat/recursion bumps, and stray `#eval`/`#check`/`#print` commands (tested by [`scripts/test_check_lean_hygiene.py`](scripts/test_check_lean_hygiene.py)).
3. The [kernel audit](GuillotineLint/AxiomCheck.lean) selects declarations by defining module from the [audit imports](GuillotineLint/Modules.lean), including private and generated declarations. It checks `Lean.collectAxioms` against `[propext, Classical.choice, Quot.sound]`, verifies 36 flagship theorems and enforces minimum declaration counts. The precompile test executable is in the manifest. The other three executable roots are checked separately to avoid conflicting `main` declarations.
4. The [gate tests](scripts/test_lean_gates.py) compare the manifest with the source inventory, exercise the production checker with omitted imports, missing theorems and forbidden dependencies, and run clean and failing examples with the package's linter flags.

The theorems do not yet cover the fused handler execution bodies in [`Guillotine/Hot.lean`](Guillotine/Hot.lean), `Bytes.zeros` table allocation, or the full multi-opcode interpreter loop. The 66,652 EEST state tests in four modes and differential unit tests check those.

## Checking documented behavior

Pass either `--dir` or `--file` to the runner. The [argument tests](scripts/test_cli_args.py) reject both together in either order. The [comparison tests](scripts/test_tools.py) reject a short sample count, malformed output hex or negative gas even if the engines agree.

The [interpreter tests](Tests.lean) distinguish a child that runs out of gas from exhaustion of the execution budget. When only the child runs out of gas, the parent resumes. The default [container command](scripts/cf_run.sh) builds the test programs and runs proof checks before the interpreter and precompile tests.

Run the selected checks in a Cloudflare Container from the repository root.

```sh
./scripts/cf_run.sh
```

Update this page in the same change as a [linked test](.smithers/doc-tests.json). The [Smithers check](https://github.com/smithersai/action/blob/201f5da6e2334d60b13ad220f33c391a5403cbab/docs/impact.md) on GitHub checks that dependency. Compilation and test execution stay in Cloudflare.
