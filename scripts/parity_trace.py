"""Validate canonical traces and profiles, including nested frames and fused steps."""

import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


BINARY = ".lake/build/bin/guillotine-lean-bench"


def account(address, code):
    return {"address": hex(address), "nonce": 0, "balance": "0x0", "code": code, "storage": []}


def trace_formats(args, output, passed, gas_used):
    def read(flag):
        rows = [json.loads(line) for line in subprocess.check_output(
            [*args, flag, "-"], text=True).splitlines()]
        return rows[:-1], rows[-1]

    fleet, summary = read("--trace")
    eip, final = read("--trace-eip3155")
    assert summary["success"] is passed and summary["output_hex"] == output
    assert summary["gas_used"] == gas_used and summary["steps"] == len(fleet) == len(eip)
    root = final.pop("stateRoot")
    assert root.startswith("0x") and len(bytes.fromhex(root[2:])) == 32
    assert final == {"gasUsed": hex(gas_used), "output": output, "pass": passed, "fork": "OSAKA"}
    for old, new in zip(fleet, eip):
        assert type(old["gas"]) is type(old["gasCost"]) is int
        assert new["gas"] == hex(old["gas"]) and new["gasCost"] == hex(old["gasCost"])
        assert "step" not in new and "tier" not in new and new["returnData"].startswith("0x")
        for k in ("pc", "op", "opName", "stack", "memSize", "depth", "refund"):
            assert old[k] == new[k]
    return eip


def admission_and_calls(fixture, path, args):
    fixture["accounts"] = [account(0x20, "0x00")]
    fixture["tx"]["input"] = "0x01"
    for fork in ("CANCUN", "PRAGUE", "OSAKA"):
        fixture["hardfork"] = fork
        floor = 21016 if fork == "CANCUN" else 21040
        for limit in (21015, 21016, 21039, 21040):
            fixture["tx"]["gas_limit"] = limit
            path.write_text(json.dumps(fixture))
            for mode in ("warm", "cold"):
                for flags in (["--trace", "-"], ["--trace-eip3155", "-"], ["--trace-profile", "-"],
                              ["--warmup", "0", "--min-samples", "1", "--max-samples", "1"]):
                    lines = subprocess.check_output([*args, "--mode", mode, *flags], text=True).splitlines()
                    r = json.loads(lines[-1])
                    if flags[0] == "--trace-eip3155":
                        assert r["pass"] == (limit >= floor) and r["gasUsed"] == hex(min(limit, floor)), r
                        assert len(lines) == 1 + int(limit >= floor)
                        continue
                    assert r["success"] == (limit >= floor) and r["gas_used"] == min(limit, floor), r
                    if flags[0] == "--trace":
                        assert r["steps"] == int(limit >= floor)

    fixture["tx"].update(input="0x", gas_limit=1000000)
    # Four PUSH0s, target, gas request. The identity precompile starts warm.
    for target, code, ok, net in [(0x40, "0x", 1, 2600), (0x40, "0x00", 1, 2600),
                                  (0x40, "0x5f5ff3", 1, 2604), (0x40, "0x5f5ffd", 0, 2604),
                                  (4, "0x", 1, 115)]:
        parent = f"0x5f5f5f5f60{target:02x}611000fa00"
        fixture["accounts"] = [account(0x20, parent), account(target, code)]
        path.write_text(json.dumps(fixture))
        rows = trace_formats(args, "0x", True, 21000 + 14 + net)
        assert rows[6]["gasCost"] == hex((100 if target == 4 else 2600) + 4096)
        assert rows[-1]["stack"] == [hex(ok)]
    # CALL with value, insufficient balance, nonempty target. Stipend comes back too.
    fixture["accounts"] = [account(0x20, "0x5f5f5f5f60016040611000f100"), account(0x40, "0x00")]
    path.write_text(json.dumps(fixture))
    rows = trace_formats(args, "0x", True, 21000 + 17 + 2600 + 9000 - 2300)
    assert rows[7]["gasCost"] == hex(2600 + 9000 + 4096) and rows[-1]["stack"] == ["0x0"]
    # Nested REVERT returns one byte to the parent even though the call failed.
    fixture["accounts"] = [account(0x20, "0x5f5f5f5f6040611000fa00"),
                           account(0x40, "0x602a5f5360015ffd")]
    path.write_text(json.dumps(fixture))
    rows = trace_formats(args, "0x", True, 21000 + 14 + 2600 + 16)
    assert rows[-2]["depth"] == 2 and rows[-1]["returnData"] == "0x2a"
    fixture["accounts"] = [account(0x20, "0xfe")]
    path.write_text(json.dumps(fixture))
    assert trace_formats(args, "0x", False, 1000000)[0]["op"] == 0xfe
    # Compare each workload with its own prestate (rejected before dispatch).
    for end, success in [("00", True), ("5f5ffd", False)]:
        fixture["accounts"] = [account(0x20, "0x60015f55" + end)]
        roots = []
        for gas in (20999, 1000000):
            fixture["tx"]["gas_limit"] = gas
            path.write_text(json.dumps(fixture))
            last = subprocess.check_output([*args, "--trace-eip3155", "-"], text=True).splitlines()[-1]
            result = json.loads(last)
            assert result["pass"] == (gas >= 21000 and success)
            roots.append(result["stateRoot"])
        assert (roots[0] != roots[1]) == success


def main():
    fixture = {
        "name": "trace_return", "hardfork": "OSAKA",
        "block": {"coinbase": "0x80", "timestamp": 0, "number": 1, "basefee": 0,
                  "gas_limit": 1000000, "prevrandao": 0, "chain_id": 1},
        "accounts": [account(0x20, "0x600260030160005260206000f3")],
        "tx": {"caller": "0x21", "to": "0x20", "gas_price": 0, "gas_limit": 1000000,
               "value": 0, "input": "0x", "access_list": []},
    }
    with TemporaryDirectory() as directory:
        path = Path(directory, "workload.json")
        path.write_text(json.dumps(fixture))
        args = [BINARY, "--workload", path]
        trace_formats(args, "0x" + "00"*31+"05", True, 21024)
        steps = [json.loads(x) for x in subprocess.check_output(
            [*args, "--trace", "-"], text=True).splitlines()]
        summary = steps.pop()
        assert summary == {"summary": True, "workload": "trace_return", "engine": "guillotine-lean",
                           "output_hex": "0x" + "00"*31+"05", "success": True, "steps": 8, "gas_used": 21024}
        pcs = [0, 2, 4, 5, 7, 8, 10, 12]
        costs = [3, 3, 3, 3, 6, 3, 3, 0]
        stacks = [[], [2], [2, 3], [5], [5, 0], [], [32], [32, 0]]
        names = ["PUSH1", "PUSH1", "ADD", "PUSH1", "MSTORE", "PUSH1", "PUSH1", "RETURN"]
        gas = 979000
        for i, step in enumerate(steps):
            assert step == {"step": i, "pc": pcs[i], "op": bytes.fromhex(
                fixture["accounts"][0]["code"][2:])[pcs[i]], "opName": names[i],
                "gas": gas, "gasCost": costs[i], "depth": 1, "tier": 0, "refund": 0,
                "stack": [hex(x) for x in stacks[i]], "memSize": 0 if i <= 4 else 32}, step
            gas -= costs[i]
        for mode in ["warm", "cold"]:
            dest = Path(directory, f"{mode}.json")
            assert subprocess.check_output([*args, "--mode", mode, "--trace-profile", dest]) == b""
            p = json.loads(dest.read_text())
            assert p["mode"] == mode and p["wall_ns"] > 0 and p["schema_version"] == 1
            for key in ("gas_used", "success", "output_hex", "engine", "workload"):
                assert p[key] == summary[key], key
            warm = mode == "warm"
            assert (p["total_evm_ops"], p["total_dispatches"]) == (8, 7 if warm else 8), p
            assert (p["tier0_ops"], p["tier1_ops"]) == ((0, 8) if warm else (8, 0)), p
            assert dict(p["top_opcodes"]) == Counter(names)
            assert dict(p["top_trigrams"]) == Counter(",".join(names[i:i+3]) for i in range(6))
            assert dict(p["top_fusions"]) == ({"PUSH_BINOP": 1} if warm else {})
        # STATICCALL -> child STATICCALL -> identity precompile.
        fixture["accounts"] = [account(0x20, "0x5f5f5f5f604061fffffa00"),
                               account(0x40, "0x5f5f5f5f6004611000fa00")]
        path.write_text(json.dumps(fixture))
        tracefile = Path(directory, "nested.ndjson")
        assert subprocess.check_output([*args, "--trace", tracefile]) == b""
        nested = [json.loads(x) for x in tracefile.read_text().splitlines()]
        summary = nested.pop()
        assert summary["success"] and summary["steps"] == len(nested)
        assert [s["step"] for s in nested] == list(range(len(nested)))
        assert [s["depth"] for s in nested] == [1]*7 + [2]*8 + [1]
        p = json.loads(subprocess.check_output([*args, "--trace-profile", "-"]))
        assert (p["call_count"], p["precompile_calls"]) == (2, {"0x04": 1}), p
        assert p["total_evm_ops"] == summary["steps"]
        triples = Counter()
        for depth in (1, 2):
            ops = [s["opName"] for s in nested if s["depth"] == depth]
            triples.update(",".join(ops[i:i+3]) for i in range(len(ops)-2))
        assert dict(p["top_trigrams"]) == triples, p
        admission_and_calls(fixture, path, args)
        # EIP-4399 changed the block word and mnemonic at Paris.
        fixture["accounts"] = [account(0x20, "0x6001440100")]
        fixture["block"].update(difficulty=17, prevrandao=31)
        for fork, mnemonic, word in [("LONDON", "DIFFICULTY", 17), ("Paris", "PREVRANDAO", 31)]:
            fixture["hardfork"] = fork
            path.write_text(json.dumps(fixture))
            rows = [json.loads(s) for s in subprocess.check_output([*args, "--trace", "-"],
                                                                  text=True).splitlines()]
            assert rows[1]["op"] == 0x44 and rows[1]["opName"] == mnemonic
            assert rows[2]["stack"] == ["0x1", hex(word)]
            p = json.loads(subprocess.check_output([*args, "--trace-profile", "-"]))
            assert dict(p["top_opcodes"])[mnemonic] == 1
            assert dict(p["top_trigrams"])[f"PUSH1,{mnemonic},ADD"] == 1
    print("step traces and profiles passed for return, fusion, nested calls, precompiles, and Paris")


def compare_leader(binary, workload):
    def run(engine, exe, flag):
        return subprocess.check_output([exe, "--workload", workload, "--engine", engine,
                                        "--mode", "warm", flag, "-"], text=True)

    left = [json.loads(x) for x in run("guillotine-cpp", binary, "--trace").splitlines()]
    right = [json.loads(x) for x in run("guillotine-lean", BINARY, "--trace").splitlines()]
    assert len(left) == len(right), (len(left), len(right))
    dynamic = []
    for i, (a, b) in enumerate(zip(left, right)):
        for key in ("engine", "tier"):
            a.pop(key, None)
            b.pop(key, None)
        if a.get("gasCost") != b.get("gasCost"):
            # Section 3 permits static cost or the exact total. Confirm a reported
            # expansion charge against the next pre-step gas reading in both VMs.
            static = {"MLOAD": 3, "MSTORE": 3, "MSTORE8": 3}
            assert i+1 < len(left) and a["gasCost"] == static.get(a["opName"]), (i,a,b)
            assert a["depth"] == left[i+1]["depth"] == b["depth"] == right[i+1]["depth"], (i,a,b)
            assert b["gasCost"] == b["gas"] - right[i+1]["gas"] == a["gas"] - left[i+1]["gas"], (i,a,b)
            dynamic.append((i,a["opName"],a.pop("gasCost"),b.pop("gasCost")))
        assert a == b, (i,a,b)
    a = json.loads(run("guillotine-cpp", binary, "--trace-profile"))
    b = json.loads(run("guillotine-lean", BINARY, "--trace-profile"))
    for key in ("schema_version", "mode", "workload", "success", "output_hex", "gas_used",
                "total_evm_ops", "sload_count", "sstore_count", "tload_count", "tstore_count",
                "keccak_count", "call_count", "create_count", "log_count", "precompile_calls",
                "top_opcodes", "top_trigrams"):
        assert a[key] == b[key], (key,a[key],b[key])
    print(f"fleet leader comparison {b['workload']}: {len(right)-1} steps, exact consensus fields; "
          f"dynamic costs (step, op, static, total): {dynamic}")
    print(f"warm profile: {b['total_evm_ops']} logical ops, {a['total_dispatches']} C++ and "
          f"{b['total_dispatches']} Lean dispatches")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--leader")
    parser.add_argument("--workload", default="/tmp/workloads/factorial.json")
    args = parser.parse_args()
    main()
    if args.leader:
        compare_leader(args.leader, args.workload)
