import Lake
open Lake DSL

package guillotine where
  -- Trail of Bits `writing-lean-proofs` mechanical linter enforcement:
  -- enable all 11 Lean 4.35 core/extra linters and treat every warning as an error.
  leanOptions := #[
    ⟨`warningAsError, true⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.deprecated, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.unnecessaryRwa, true⟩,
    ⟨`linter.unusedRCasesPattern, true⟩,
    ⟨`linter.tactic.unusedName, true⟩,
    ⟨`linter.extra.unreachableTactic, true⟩,
    ⟨`linter.extra.dupNamespace, true⟩,
    ⟨`linter.extra.unusedDecidableInType, true⟩,
    ⟨`linter.loopingSimpArgs, true⟩
  ]
  moreLeancArgs := #["-O3", "-march=x86-64-v3", "-fno-slp-vectorize", "-Wno-ignored-attributes", "-include", (__dir__ / "native" / "float_bits.h").toString]
  moreLinkArgs := #["-L/opt/evm-deps/lib", "-lckzg", "-lblst", "-lsecp256k1",
    "-lmcl", "-lcrypto", "-lgmp", "/usr/lib/x86_64-linux-gnu/libstdc++.so.6", "-lpthread", "-lm"]

target precompileO pkg : System.FilePath := do
  let src ← inputFile (pkg.dir / "native" / "precompile.c") true
  buildO (pkg.buildDir / "native" / "precompile.o") src
    #["-I" ++ (← getLeanIncludeDir).toString]
    #["-I/opt/evm-deps/include", "-O3", "-march=x86-64-v3", "-fPIC", "-Wno-deprecated-declarations"] "clang"

lean_lib GuillotineSpec
@[default_target] lean_lib Guillotine where
  moreLinkObjs := #[precompileO]

-- Repository-wide kernel axiom & vacuity audit (`Lean.collectAxioms` over every declaration).
lean_lib GuillotineLint

/-- Programs that import `Lean.Data.Json` start by calling `lean_initialize`. The default
    definition initializes every `Lean` module and so links the whole compiler and elaborator.
    The toolchain's `libinitialize_minimal.a` initializes only what the runtime itself needs;
    each imported module still initializes its own imports. It is sound for programs that never
    elaborate Lean source. -/
def withoutElaborator : Array String := #["-linitialize_minimal"]

lean_exe «guillotine-lean-eest» where
  root := `Eest
  moreLinkArgs := withoutElaborator

lean_exe «guillotine-lean-bench» where
  root := `Bench
  moreLinkArgs := withoutElaborator

lean_exe «guillotine-lean-test» where
  root := `Tests

lean_exe «precompile-tests» where
  root := `Guillotine.PrecompileTests
