"""Compare the baseline and candidate to Zig on a nonempty workload selection."""
import argparse
import json
from pathlib import Path
import statistics
import sys

if __package__:
    from .parity import measure, speed_ratio
else:
    from parity import measure, speed_ratio


BASE = Path("/tmp/base-bench")
WORKLOADS = Path("/tmp/workloads")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("names", nargs="?", default="all")
    parser.add_argument("samples", nargs="?", type=int, default=5)
    args = parser.parse_args(argv)
    args.warmup = 2
    if args.samples < 1:
        parser.error("samples must be positive")
    paths = [p for p in sorted(WORKLOADS.glob("[!.]*.json")) if "tx" in json.loads(p.read_text())]
    if args.names != "all":
        names = set(args.names.split(","))
        missing = names.difference(p.stem for p in paths)
        if missing:
            parser.error(f"unknown workloads: {sorted(missing)}")
        paths = [p for p in paths if p.stem in names]
    if not paths:
        parser.error("no workloads selected")
    if not BASE.is_file():
        parser.error(f"missing baseline: {BASE}")
    ratios = {"warm": [], "cold": []}
    bad = 0
    for p in paths:
        for mode, values in ratios.items():
            try:
                zig = measure("/tmp/bins/guillotine-compare", "guillotine", p, mode, args)
                base = measure(str(BASE), "guillotine-lean", p, mode, args)
                new = measure(".lake/build/bin/guillotine-lean-bench", "guillotine-lean", p, mode, args)
                for key in ("workload", "success", "gas_used", "output_hex"):
                    if not zig[key] == base[key] == new[key]:
                        raise ValueError(f"{key} mismatch: Zig {zig[key]!r}, base {base[key]!r}, new {new[key]!r}")
                z, b, n = (row["median_ns"] for row in (zig, base, new))
                ratio, speedup = speed_ratio(z, n), speed_ratio(b, n)
            except (ValueError, OSError, ArithmeticError) as exc:
                print(p.stem, mode, "ERROR", exc, file=sys.stderr)
                bad += 1
                continue
            values.append(ratio)
            print(f"{p.stem:28s} {mode} zig {z/1e3:10.2f} base {b/1e3:10.2f} new {n/1e3:10.2f} us  "
                  f"ratio {ratio:.4f} speedup {speedup:.2f}x OK", flush=True)
    if bad:
        print("failed comparisons", bad, file=sys.stderr)
        return 1
    for mode, values in ratios.items():
        print(mode, "median ratio", round(statistics.median(values), 4), "n", len(values),
              ">=0.25:", sum(x >= 0.25 for x in values))
    return 0


if __name__ == "__main__":
    sys.exit(main())
