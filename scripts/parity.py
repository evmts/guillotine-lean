"""Compare all 45 fleet workloads in warm and cold mode, inside cf_run.sh."""

import argparse
import concurrent.futures
import json
import math
import re
from pathlib import Path
import statistics
import subprocess
import sys


def measure(binary, engine, path, mode, args):
    command = [
        binary, "--engine", engine, "--mode", mode, "--workload", str(path),
        "--warmup", str(args.warmup), "--min-samples", str(args.samples),
        "--max-samples", str(args.samples), "--target-ms", "0",
    ]
    run = subprocess.run(command, text=True, capture_output=True)
    if run.returncode:
        raise ValueError(f"{engine} exited {run.returncode}: {run.stderr[-4000:]}")
    row = json.loads(run.stdout)
    if not isinstance(row, dict):
        raise ValueError(f"{engine} returned a non-object measurement")
    for key, expected in [("status", "ok"), ("mode", mode), ("engine", engine)]:
        if row.get(key) != expected:
            raise ValueError(f"{engine} returned {key}={row.get(key)!r}")
    count = row.get("samples" if engine == "guillotine-lean" else "sample_count")
    if type(count) is not int or count != args.samples:
        raise ValueError(f"unexpected {engine} sample count: {count!r}")
    for key, kind in (("workload", str), ("success", bool), ("gas_used", int), ("output_hex", str)):
        if type(row.get(key)) is not kind:
            raise ValueError(f"{engine} returned invalid {key}")
    if row["gas_used"] < 0 or not re.fullmatch(r"0x(?:[a-fA-F0-9]{2})*", row["output_hex"]):
        raise ValueError(f"{engine} returned invalid gas or output bytes")
    for key in ("median_ns", "mean_ns", "p95_ns"):
        if (type(row.get(key)) not in (int, float) or not math.isfinite(row[key]) or
                row[key] < 0 or (key == "median_ns" and row[key] == 0)):
            raise ValueError(f"{engine} returned invalid {key}")
    return row


def speed_ratio(before, after):
    ratio = before / after
    if not math.isfinite(ratio) or ratio <= 0:
        raise ValueError("invalid speed ratio")
    return ratio


def compare(path, mode, args):
    zig = measure("/tmp/bins/guillotine-compare", "guillotine", path, mode, args)
    lean = measure(".lake/build/bin/guillotine-lean-bench", "guillotine-lean", path, mode, args)
    errors = {}
    for key in ("workload", "success", "gas_used", "output_hex"):
        if key not in zig or key not in lean or type(zig[key]) != type(lean[key]) or zig[key] != lean[key]:
            errors[key] = {"zig": zig.get(key), "lean": lean.get(key)}
    return {
        "workload": path.stem, "mode": mode, "match": not errors, "diff": errors,
        "zig_ns": zig["median_ns"], "lean_ns": lean["median_ns"],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1, help="Use one job for benchmark measurements")
    parser.add_argument("--samples", type=int, default=1)
    parser.add_argument("--warmup", type=int, default=0)
    parser.add_argument("--workload", help="Run an individual workload by file stem")
    args = parser.parse_args()
    if args.jobs < 1 or args.samples < 1 or args.warmup < 0:
        parser.error("jobs and samples must be positive, warmup must be nonnegative")
    paths = [p for p in sorted(Path("/tmp/workloads").glob("[!.]*.json"))
             if "tx" in json.loads(p.read_text())]
    if len(paths) != 45:
        sys.exit(f"expected 45 workload files, found {len(paths)}")
    if args.workload:
        paths = [p for p in paths if p.stem == args.workload]
        if not paths:
            sys.exit("unknown workload")
    tasks = [(p, m) for p in paths for m in ("warm", "cold")]
    succeeded = 0
    ratios = {"warm": [], "cold": []}
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        futures = {pool.submit(compare, p, m, args): (p, m) for p, m in tasks}
        for future in concurrent.futures.as_completed(futures):
            p, m = futures[future]
            try:
                row = future.result()
                if row["match"]:
                    ratios[m].append(speed_ratio(row["zig_ns"], row["lean_ns"]))
                    succeeded += 1
            except Exception as exc:
                row = {"workload": p.stem, "mode": m, "match": False, "error": str(exc)}
            print(json.dumps(row), flush=True)
    print(f"exact parity {succeeded}/{len(tasks)}")
    if succeeded != len(tasks):
        return 1
    for mode, values in ratios.items():
        print(f"{mode} median Zig/Lean speed ratio {statistics.median(values):.6f}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
