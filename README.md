# guillotine-lean

**guillotine-lean passes all 66,652 official Ethereum state tests in EEST `tests@v21.0.3` from Frontier through Osaka**, in adaptive mode, forced Tier 0 and forced Tier 1. Its primary purpose is to serve as an experimental cross-language testbed for improving the [official Zig Guillotine EVM](https://github.com/evmts/guillotine). The project is MIT-licensed, and anyone is welcome to fork it.

The native interpreter is written in Lean 4.35.0. Cold frames validate JUMPDESTs on demand. Tier 1 compiles an opcode schedule with fused handlers. The Lean implementation owns the four-limb word type, memory, accounts, storage, access lists, journal and bytecode analysis. Heavy cryptographic precompiles use C bindings.

## Verification

Run the unit tests and proofs inside the project's Cloudflare Container. The fixture runner retrieves the pinned EEST archive inside the container and checks transaction validation, receipts when present, log hashes and post-state trie roots.

```sh
./scripts/cf_run.sh
NEED_EEST=1 ./scripts/cf_run.sh
```

The EEST archive contains 10,693 fixture files. Its 16,907 Amsterdam entries are outside the Frontier–Osaka interval and reported separately.
