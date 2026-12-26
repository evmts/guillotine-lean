"""Opcodes without a batched handler. Counts cannot identify input-dependent fallback."""
import json, subprocess, pathlib
HOT = set("ADD MUL SUB DIV SDIV MOD SMOD ADDMOD MULMOD EXP SIGNEXTEND LT GT SLT SGT EQ ISZERO AND OR XOR NOT BYTE SHL SHR SAR CLZ KECCAK256 CALLDATALOAD CALLDATASIZE CALLDATACOPY CODESIZE CODECOPY POP MLOAD MSTORE MSTORE8 JUMP JUMPI PC MSIZE GAS JUMPDEST MCOPY PUSH0".split())


def unsupported(profile):
    return [(k, n) for k, n in profile["top_opcodes"]
            if k not in HOT and not k.startswith(("PUSH", "DUP", "SWAP"))]


def main():
    tot = {}
    for p in sorted(pathlib.Path("/tmp/workloads").glob("[!.]*.json")):
        if "tx" not in json.loads(p.read_text()):
            continue
        d = json.loads(subprocess.check_output([
            ".lake/build/bin/guillotine-lean-bench", "--workload", str(p),
            "--mode", "cold", "--trace-profile", "-"], text=True))
        slow = unsupported(d)
        count = sum(n for _, n in slow)
        for k, n in slow:
            tot[k] = tot.get(k, 0) + n
        print(f"{p.stem:26s} ops {d['total_evm_ops']:9d} disp {d['total_dispatches']:9d} "
              f"no handler {count:7d} proofs {d['jumpdest_proofs']:4d} "
              f"blocks {d['blocks_compiled']:4d} t0 {d['tier0_ops']:8d} {slow[:6]}")
    print(sorted(tot.items(), key=lambda kv: -kv[1])[:25])


if __name__ == "__main__":
    main()
