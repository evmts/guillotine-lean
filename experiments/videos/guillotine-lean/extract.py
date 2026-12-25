"""Rebuild data/source.json from an unpacked source tree: python3 extract.py SRC_DIR"""
import json, pathlib, re, statistics, sys

SHA = "56a3ccfb99c56d65944f48622b4a1fc5d8b76321"
EXCERPTS = {  # name: (path, first line, last line)
    "test": ("Tests.lean", 31, 34),
    "arrive": ("Guillotine/Analysis.lean", 364, 371),
    "jump": ("Guillotine/Hot.lean", 84, 86),
    "jumpdest": ("Guillotine/Hot.lean", 376, 376),
    "theorem": ("Guillotine/Proofs.lean", 241, 246),
    "stages": ("scripts/check_proofs.sh", 9, 20),
}
THEOREM = re.compile(r"^\s*(?:@\[[^]]*\]\s*)?(private |protected )?theorem\b", re.M)


def extract(root):
    root = pathlib.Path(root)
    read = lambda p: (root / p).read_text(encoding="utf-8")
    rows = []
    for line in read("BENCHMARKS.md").splitlines():
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) == 11 and cells[0].startswith("`"):
            v = [float(c.replace(",", "").rstrip("×")) for c in cells[1:]]
            # Zig, before and after medians in microseconds, warm then cold
            rows.append([cells[0].strip("`"), v[0], v[1], v[2], v[5], v[6], v[7]])
    med = lambda z, x: round(statistics.median(r[z] / r[x] for r in rows), 3)
    marks = [m.group(1) for d in ("Guillotine", "GuillotineSpec")
             for f in sorted((root / d).rglob("*.lean")) for m in THEOREM.finditer(f.read_text(encoding="utf-8"))]
    readme = read("README.md")
    return {
        "sha": SHA,
        "rows": rows,
        "medians": {"warm": [med(1, 2), med(1, 3)], "cold": [med(4, 5), med(4, 6)]},
        "slower": {"warm": sum(r[3] > r[2] for r in rows), "cold": sum(r[6] > r[5] for r in rows)},
        "theorems": {"all": len(marks), "public": sum(m != "private " for m in marks)},
        "modes": re.findall(r"^\| (Adaptive|Forced Tier 0|Forced Tier 1|Reference) \| ([\d,]+) \| (\d+) \|", readme, re.M),
        "excerpts": {k: {"path": p, "first": a, "lines": read(p).splitlines()[a - 1:b]}
                     for k, (p, a, b) in EXCERPTS.items()},
    }


if __name__ == "__main__":
    out = pathlib.Path(__file__).parent / "data/source.json"
    out.write_text(json.dumps(extract(sys.argv[1]), ensure_ascii=False, indent=0) + "\n", encoding="utf-8")
    print("wrote", out)
