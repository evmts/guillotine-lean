"""Really run the tutorial and record it: python3 capture_product.py SRC_DIR WORK_DIR

Copies SRC_DIR to WORK_DIR (which must not exist), so the source tree is untouched.
Runs only stage 1 of scripts/check_proofs.sh, which needs Python and no Lean build.
"""
import json, pathlib, platform, shutil, subprocess, sys

HONEST = """-- no sorry in this proof
theorem demo : 1 + 1 = 2 := by
  decide
"""
FAKE = """-- no sorry in this proof
theorem demo : 1 + 1 = 3 := by
  sorry
"""
GATE = ["scripts/check_lean_hygiene.py", "--stats"]
UNIT = ["-m", "unittest", "scripts/test_check_lean_hygiene.py"]


def main(src, work):
    work = pathlib.Path(work)
    shutil.copytree(src, work)
    demo = work / "Guillotine/Demo.lean"
    runs = []

    def run(label, args):
        p = subprocess.run([sys.executable, "-B", *args], cwd=work, text=True, capture_output=True)
        runs.append({"label": label, "cmd": "python3 -B " + " ".join(args), "exit": p.returncode,
                     "out": (p.stdout + p.stderr).strip().splitlines()})

    run("clean", GATE)
    demo.write_text(HONEST, encoding="utf-8")
    run("honest", GATE)
    demo.write_text(FAKE, encoding="utf-8")
    run("fake", GATE)
    demo.write_text(HONEST, encoding="utf-8")
    run("repaired", GATE)
    run("unit", UNIT)
    data = {"python": platform.python_version(), "honest": HONEST, "fake": FAKE, "runs": runs}
    out = pathlib.Path(__file__).parent / "data/transcript.json"
    out.write_text(json.dumps(data, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    for r in runs:
        print(r["label"], r["exit"], r["out"])


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
