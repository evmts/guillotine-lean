"""Container-only regression tests for benchmark and profiling helpers."""
from contextlib import redirect_stderr, redirect_stdout
import io
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from scripts import ab, hotpath, parity, slowops


class Measurements(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.folder = Path(temp.name)
        for i in range(45):
            (self.folder / f"case{i}.json").write_text('{"tx":{}}')
        self.base = self.folder / "baseline"
        self.base.touch()
        self.issue = ""
        self.out = io.StringIO()

    def run_binary(self, command, **kwargs):
        def arg(name):
            return command[command.index("--" + name) + 1]

        name = Path(arg("workload")).stem
        row = dict(workload=name, engine=arg("engine"), mode=arg("mode"), status="ok",
                   samples=int(arg("min-samples")), median_ns=12, mean_ns=12, p95_ns=12,
                   success=True, gas_used=21000, output_hex="0x")
        if row["engine"] == "guillotine":
            row["sample_count"] = row.pop("samples")
            if self.issue == "short":
                row["sample_count"] -= 1
        if self.issue == "bad-output":
            row["output_hex"] = "0x0"
        if self.issue == "negative-gas":
            row["gas_used"] = -1
        if command[0].endswith("guillotine-lean-bench") and name == "case0" and row["mode"] == "warm":
            if self.issue == "zero":
                row["median_ns"] = 0
            elif self.issue == "mismatch":
                row["gas_used"] += 1
            elif self.issue == "exit":
                return subprocess.CompletedProcess(command, 7, "", "candidate failed")
        return subprocess.CompletedProcess(command, 0, json.dumps(row), "")

    def test_one_zero_median_reduces_total(self):
        self.issue = "zero"
        with patch.object(parity, "Path", return_value=self.folder), patch("sys.argv", ["parity.py"]), \
                patch.object(subprocess, "run", self.run_binary), redirect_stdout(self.out):
            self.assertEqual(parity.main(), 1)
        lines = self.out.getvalue().splitlines()
        self.assertEqual(lines.pop(), "exact parity 89/90")
        failed = [row for row in map(json.loads, lines) if not row["match"]]
        self.assertEqual(len(failed), 1)
        self.assertIn("invalid median_ns", failed[0]["error"])

    def compare(self, names="case0"):
        with patch.object(ab, "WORKLOADS", self.folder), patch.object(ab, "BASE", self.base), \
                patch.object(subprocess, "run", self.run_binary), redirect_stdout(self.out), redirect_stderr(self.out):
            return ab.main([names])

    def test_agreement_cannot_validate_malformed_results(self):
        for issue in ("short", "bad-output", "negative-gas"):
            with self.subTest(issue=issue):
                self.issue = issue
                self.assertEqual(self.compare(), 1)

    def test_ab_selection(self):
        for names in ("missing", "case0,missing"):
            with self.assertRaises(SystemExit) as caught:
                self.compare(names)
            self.assertEqual(caught.exception.code, 2)

    def test_ab_requires_baseline(self):
        self.base.unlink()
        with self.assertRaises(SystemExit) as caught:
            self.compare()
        self.assertEqual(caught.exception.code, 2)
        self.assertIn("missing baseline", self.out.getvalue())

    def test_ab_failure_and_control(self):
        self.assertEqual(self.compare(), 0)
        for issue in ("zero", "mismatch", "exit"):
            with self.subTest(issue=issue):
                self.issue = issue
                self.assertEqual(self.compare(), 1)


# prof.sh disables name and position compression and requests instruction addresses.
PROFILE = """positions: instr line
events: Ir
fn=lp_guillotine_Hot_loop
0x400120 12 8
cfn=lean_alloc
calls=2 0x400180 18
0x400120 12 100
0x400120 12 4
0x400124 13 7
fn=lean_alloc
0x400180 18 100
"""


class Profiles(unittest.TestCase):
    def test_self_costs(self):
        self.assertEqual(hotpath.instruction_counts(PROFILE.splitlines(), "Hot_loop"),
                         {0x400120: 12, 0x400124: 7})
        with self.assertRaises(ValueError):
            hotpath.instruction_counts(["positions: line", "events: Ir", "fn=Hot_loop", "7 99"], "Hot_loop")

    def test_mcopy_has_handler(self):
        profile = {"top_opcodes": [["MCOPY", 3], ["PUSH0", 2], ["SLOAD", 1]]}
        self.assertEqual(slowops.unsupported(profile), [("SLOAD", 1)])

    def test_profiler_failures(self):
        with tempfile.TemporaryDirectory() as tmp:
            env = {**os.environ, "PATH": tmp + os.pathsep + os.environ["PATH"]}
            profiler = Path(tmp, "valgrind")
            annotate = Path(tmp, "callgrind_annotate")
            for program in (profiler, annotate):
                program.touch()
                program.chmod(0o700)
            name = Path(tmp).name
            argv = ["bash", "scripts/prof.sh", name, "cold"]
            dest = Path(f"/tmp/cg.{name}.cold")
            self.addCleanup(dest.unlink, missing_ok=True)
            dest.write_text("stale")
            profiler.write_text("#!/bin/bash\necho failed >&2\nexit 9\n")
            result = subprocess.run(argv, env=env, capture_output=True, text=True)
            self.assertEqual(result.returncode, 9)
            self.assertIn("failed", result.stderr)
            self.assertEqual(result.stdout, "")
            profiler.write_text("""#!/bin/bash
[[ "$*" == *--dump-instr=yes* && "$*" == *--compress-pos=no* && "$*" == *--compress-strings=no* ]] || exit 8
for arg; do
  if [[ "$arg" == --callgrind-out-file=* ]]; then
    cat > "${arg#*=}" <<'END'
""" + PROFILE + """END
  fi
done
""")
            for body, code in [("exit 6", 6), ("echo unrelated", 1), ("echo '42 lp_guillotine_Hot_loop'", 0)]:
                annotate.write_text("#!/bin/bash\n" + body + "\n")
                result = subprocess.run(argv, env=env, capture_output=True, text=True)
                self.assertEqual(result.returncode, code, result)
                self.assertEqual(dest.read_text(), "stale" if code else PROFILE)
