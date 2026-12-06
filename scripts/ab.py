"""A/B: baseline binary vs new binary vs Zig on selected workloads, alternating order."""
import json, subprocess, sys, statistics
names = sys.argv[1].split(",") if len(sys.argv) > 1 and sys.argv[1] != "all" else None
import pathlib
paths = [p for p in sorted(pathlib.Path("/tmp/workloads").glob("[!.]*.json")) if "tx" in json.loads(p.read_text())]
if names: paths = [p for p in paths if p.stem in names]
samples = sys.argv[2] if len(sys.argv) > 2 else "5"
def run(binary, engine, p, mode):
    r = subprocess.run([binary, "--engine", engine, "--mode", mode, "--workload", str(p), "--warmup", "2",
                        "--min-samples", samples, "--max-samples", samples, "--target-ms", "0"], text=True, capture_output=True)
    if r.returncode: return {"err": r.stderr[-300:]}
    return json.loads(r.stdout)
ratios = {"warm": [], "cold": []}; bad = 0
for p in paths:
    for mode in ("warm", "cold"):
        z = run("/tmp/bins/guillotine-compare", "guillotine", p, mode)
        b = run("/tmp/base-bench", "guillotine-lean", p, mode) if pathlib.Path("/tmp/base-bench").exists() else {}
        n = run(".lake/build/bin/guillotine-lean-bench", "guillotine-lean", p, mode)
        if "err" in n: print(p.stem, mode, "ERR", n["err"]); bad += 1; continue
        ok = all(z.get(k) == n.get(k) for k in ("success", "gas_used", "output_hex"))
        if not ok: bad += 1
        ratio = z["median_ns"] / n["median_ns"]
        ratios[mode].append(ratio)
        print(f"{p.stem:28s} {mode} zig {z['median_ns']/1e3:10.2f} base {b.get('median_ns',0)/1e3:10.2f} new {n['median_ns']/1e3:10.2f} us  ratio {ratio:.4f} speedup {b.get('median_ns',0)/n['median_ns']:.2f}x {'OK' if ok else 'MISMATCH gas '+str(z.get('gas_used'))+' vs '+str(n.get('gas_used'))+' succ '+str(z.get('success'))+'/'+str(n.get('success'))}", flush=True)
for mode, v in ratios.items():
    if v: print(mode, "median ratio", round(statistics.median(v), 4), "n", len(v), ">=0.25:", sum(x >= 0.25 for x in v))
print("mismatches", bad)
