import Lake
open Lake DSL

package guillotine where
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

lean_exe «guillotine-lean-eest» where
  root := `Eest

lean_exe «guillotine-lean-bench» where
  root := `Bench

lean_exe «guillotine-lean-test» where
  root := `Tests

lean_exe «precompile-tests» where
  root := `Guillotine.PrecompileTests
