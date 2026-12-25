"""Measure the repository's compare_leader against stream and digest comparison.

    python3 bench.py --engine BIN --original scripts/parity_trace.py --out DIR faults|scale

`faults` seeds bugs and scores localisation. `scale` times matching runs and one late
fault as the step count grows. The original file is imported unmodified; only its
BINARY constant is pointed at the stand-in engine.
"""

import argparse
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import sys
import tempfile
import time

import workloads

HERE = Path(__file__).resolve().parent
SHIM = """import importlib.util, sys
spec = importlib.util.spec_from_file_location('parity_trace', sys.argv[1])
m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
m.BINARY = sys.argv[2]
m.compare_leader(sys.argv[2], sys.argv[3])"""


def execute(command, cap_gib, fault="", stdout=None):
    """Run a command, returning status, output, seconds and peak RSS of the largest process."""
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        limit = int(cap_gib * 2**30)
        start = time.monotonic()
        child = subprocess.Popen(command, stdout=stdout or out, stderr=err, env={**os.environ, "MINI_FAULT": fault},
                                 preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_AS, (limit, limit)))
        _, status, usage = os.wait4(child.pid, 0)
        seconds = time.monotonic() - start
        child.returncode = os.waitstatus_to_exitcode(status)
        out.seek(0), err.seek(0)
        return child.returncode, out.read().decode(), err.read().decode(), seconds, usage.ru_maxrss / 1024


def compare(tool, args, path, fault=""):
    if tool == "original":
        command = [sys.executable, "-c", SHIM, args.original, args.engine, str(path)]
    else:
        command = [sys.executable, str(HERE / "divergence.py"), "--left", args.engine, "--right", args.engine,
                   "--workload", str(path), "--method", tool]
    code, out, err, seconds, rss = execute(command, args.cap_gib, fault)
    hit = re.search(r"FAULT (\w+) ?(\d+)?", err)
    row = {"tool": tool, "seconds": round(seconds, 3), "rss_mib": round(rss, 1),
           "fault_step": int(hit[2]) if hit and hit[2] else None}
    if tool == "original":
        found = re.search(r"AssertionError: \((\d+), (\{|\d+)", err)
        if code == 0:
            row["result"] = "agree"
        elif found and found[2] == "{":
            row["result"], row["row_reported"] = "step", int(found[1])
        elif found:
            row["result"] = "lengths only"
        else:
            row["result"] = "MemoryError" if "MemoryError" in err else f"failed: {err[-200:]}"
        row["message_bytes"] = len(err)
    else:
        report = json.loads(out) if out else {"error": err[-200:]}
        row["result"] = "agree" if report.get("agree") else "step" if report.get("culprit") else str(report)
        row["message_bytes"] = len(out)
        if report.get("culprit"):
            row["culprit"], row["kind"] = report["culprit"]["step"], report["kind"]
    return row


def blame(row, kind):
    """Step the tool blames. The original prints the row after the faulty step."""
    if row["tool"] != "original":
        return row.get("culprit")
    return None if "row_reported" not in row else row["row_reported"] - (kind != "cost")


def save(name, args, n):
    path = Path(args.out, f"{name}-{n}.json")
    path.write_text(json.dumps(workloads.MAKERS[name](n)))
    code, out, err, _, _ = execute([args.engine, "--workload", str(path), "--digest", "1000000000000"], 4)
    assert code == 0, err
    return path, json.loads(out.splitlines()[-1])["steps"]


def faults(args):
    tools = ["original", "stream", "digest"]
    score = {t: {} for t in tools}
    for name in workloads.MAKERS:
        path, steps = save(name, args, args.size)
        for tool in tools:
            row = compare(tool, args, path)
            print(json.dumps({"workload": name, "steps": steps, "fault": "none", **row}), flush=True)
            score[tool].setdefault("control", []).append("exact" if row["result"] == "agree" else "wrong")
        for kind in ("gas", "value", "mem", "jump", "halt", "cost"):
            for part in (0.1, 0.5, 0.95):
                for tool in tools:
                    row = compare(tool, args, path, f"guillotine-lean:{kind}:{int(steps * part)}")
                    truth, step = row["fault_step"], blame(row, kind)
                    if truth is None and row["result"] == "agree" and kind in ("mem", "cost") and tool != "digest":
                        grade = "no eligible step"
                    elif row["result"] == "agree":
                        grade = "missed" if truth is not None else "no eligible step"
                    elif step is None:
                        grade = row["result"]
                    else:
                        grade = "exact" if step == truth else "late" if step > truth else "wrong"
                    score[tool].setdefault(kind, []).append(grade)
                    print(json.dumps({"workload": name, "steps": steps, "fault": kind, "at": part, "grade": grade, **row}), flush=True)
    for tool in tools:
        print(tool, json.dumps({k: {g: v.count(g) for g in sorted(set(v))} for k, v in score[tool].items()}))


def scale(args):
    for name, n in (item.split(":") for item in args.sizes.split(",")):
        path, steps = save(name, args, int(n))
        for label, flags in (("no output", []), ("digest", ["--digest", "4096"]), ("ndjson", ["--trace", "-"])):
            if label == "ndjson" and steps > args.ndjson_max:
                continue
            times = [execute([args.engine, "--workload", str(path), *flags], 4, stdout=subprocess.DEVNULL)[3]
                     for _ in range(3)]
            print(json.dumps({"workload": name, "steps": steps, "engine_only": label, "best_seconds": round(min(times), 4)}), flush=True)
        for tool in args.tools.split(","):
            if tool != "digest" and steps > args.ndjson_max:
                continue
            for fault in ("", f"guillotine-lean:value:{int(steps * 0.95)}"):
                row = compare(tool, args, path, fault)
                print(json.dumps({"workload": name, "steps": steps, "fault": fault.split(":")[1] if fault else "none", **row}), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--engine", required=True)
    p.add_argument("--original", required=True)
    p.add_argument("--out", required=True)
    p.add_argument("--cap-gib", type=float, default=4)
    p.add_argument("--size", type=int, default=1000, help="loop iterations for the fault matrix")
    p.add_argument("--sizes", default="product:1386,deep:1386,product:13860,product:138600,product:7700000")
    p.add_argument("--ndjson-max", type=int, default=2_000_000)
    p.add_argument("--tools", default="original,stream-parse-all,stream,digest")
    p.add_argument("what", choices=["faults", "scale"])
    a = p.parse_args()
    {"faults": faults, "scale": scale}[a.what](a)
