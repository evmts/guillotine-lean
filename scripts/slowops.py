"""Share of logical opcodes that leave the batched loop, per workload (from --trace-profile)."""
import json, subprocess, pathlib
HOT = set("ADD MUL SUB DIV SDIV MOD SMOD ADDMOD MULMOD EXP SIGNEXTEND LT GT SLT SGT EQ ISZERO AND OR XOR NOT BYTE SHL SHR SAR CLZ KECCAK256 CALLDATALOAD CALLDATASIZE CALLDATACOPY CODESIZE CODECOPY POP MLOAD MSTORE MSTORE8 JUMP JUMPI PC MSIZE GAS JUMPDEST PUSH0".split())
tot = {}
for p in sorted(pathlib.Path("/tmp/workloads").glob("[!.]*.json")):
    if "tx" not in json.loads(p.read_text()): continue
    r = subprocess.run([".lake/build/bin/guillotine-lean-bench", "--workload", str(p), "--mode", "cold", "--trace-profile", "-"], capture_output=True, text=True)
    d = json.loads(r.stdout)
    slow = [(k, n) for k, n in d["top_opcodes"] if k not in HOT and not k.startswith(("PUSH", "DUP", "SWAP"))]
    s = sum(n for _, n in slow)
    for k, n in slow: tot[k] = tot.get(k, 0) + min(n, 2000)
    print(f"{p.stem:26s} ops {d['total_evm_ops']:9d} disp {d['total_dispatches']:9d} slow {s:7d} proofs {d['jumpdest_proofs']:4d} blocks {d['blocks_compiled']:4d} t0 {d['tier0_ops']:8d} {slow[:6]}")
print(sorted(tot.items(), key=lambda kv: -kv[1])[:25])
