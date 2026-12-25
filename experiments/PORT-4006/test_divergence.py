"""Tests. Compiles engine.c with sanitizers: python3 -m unittest -v test_divergence"""

import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

import workloads

HERE = Path(__file__).resolve().parent


class Divergence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.temp = TemporaryDirectory()
        cls.dir = Path(cls.temp.name)
        cls.engine = str(cls.dir / "engine")
        subprocess.run(["gcc", "-std=gnu11", "-Wall", "-Wextra", "-Werror", "-g", "-O1", "-fsanitize=address,undefined",
                        "-fno-sanitize-recover", "-o", cls.engine, HERE / "engine.c"], check=True)
        cls.paths = {}
        for name, make in workloads.MAKERS.items():
            cls.paths[name] = cls.dir / f"{name}.json"
            cls.paths[name].write_text(json.dumps(make(60)))

    @classmethod
    def tearDownClass(cls):
        cls.temp.cleanup()

    def run_engine(self, path, *flags, fault="", **env):
        env = {**os.environ, "ASAN_OPTIONS": "detect_leaks=0", "MINI_FAULT": fault, **env}
        r = subprocess.run([self.engine, "--workload", str(path), *flags], env=env, capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stderr)
        return r.stdout.splitlines()

    def find(self, path, method, fault="", window=64, right=None):
        r = subprocess.run([sys.executable, HERE / "divergence.py", "--left", self.engine, "--right", right or self.engine,
                            "--workload", str(path), "--method", method, "--window", str(window)],
                           env={**os.environ, "ASAN_OPTIONS": "detect_leaks=0", "MINI_FAULT": fault},
                           capture_output=True, text=True)
        truth = [int(x.split()[-1]) for x in r.stderr.splitlines() if x.startswith("FAULT") and "none" not in x]
        return r.returncode, json.loads(r.stdout), truth[0] if truth else None

    def test_repository_trace_expectations(self):
        """The same programs and expected rows as scripts/parity_trace.py main()."""
        path = self.dir / "return.json"
        path.write_text(json.dumps(workloads.fixture("r", [(0x20, "0x600260030160005260206000f3")], 1000000)))
        *rows, end = map(json.loads, self.run_engine(path, "--trace", "-"))
        self.assertEqual([r["pc"] for r in rows], [0, 2, 4, 5, 7, 8, 10, 12])
        self.assertEqual([r["gasCost"] for r in rows], [3, 3, 3, 3, 6, 3, 3, 0])
        self.assertEqual([r["stack"] for r in rows], [[hex(x) for x in s] for s in ([], [2], [2, 3], [5], [5, 0], [], [32], [32, 0])])
        self.assertEqual((end["steps"], end["gas_used"], end["output_hex"]), (8, 21024, "0x" + "00" * 31 + "05"))
        path.write_text(json.dumps(workloads.fixture("n", [(0x20, "0x5f5f5f5f604061fffffa00"), (0x40, "0x5f5f5f5f6004611000fa00")], 1000000)))
        *rows, end = map(json.loads, self.run_engine(path, "--trace", "-"))
        self.assertEqual([r["depth"] for r in rows], [1] * 7 + [2] * 8 + [1])
        self.assertTrue(end["success"])

    def test_word_arithmetic(self):
        x, n = 1, 60
        for i in range(n, 0, -1):
            x = (x * i + 3) % 2**256
        self.assertEqual(int(json.loads(self.run_engine(self.paths["product"])[-1])["output_hex"], 16), x)

    def test_incremental_hash_and_modes(self):
        for name, path in self.paths.items():
            with self.subTest(name):
                self.run_engine(path, "--digest", "64", MINI_PARANOID="1")
                plain, digest = (json.loads(self.run_engine(path, *f)[-1]) for f in ([], ["--digest", "64"]))
                traced = json.loads(self.run_engine(path, "--trace", "-")[-1])
                self.assertEqual({**plain, "steps": 0}, {**traced, "steps": 0})
                self.assertEqual(digest, traced)
                part = [json.loads(r)["step"] for r in self.run_engine(path, "--trace", "-", "--from", "100", "--to", "140")]
                self.assertEqual(part, list(range(100, 140)))

    def test_agreement_is_not_flagged(self):
        """Negative control. The engines still differ in static versus total memory cost."""
        for name, path in self.paths.items():
            for method in ("stream", "stream-parse-all", "digest"):
                for window in (1, 7, 64, 10**9):
                    with self.subTest((name, method, window)):
                        code, report, _ = self.find(path, method, window=window)
                        self.assertEqual((code, report["agree"]), (0, True), report)
                        if method != "digest":
                            break

    def test_every_fault_is_blamed_on_its_step(self):
        for name, path in self.paths.items():
            steps = json.loads(self.run_engine(path, "--digest", "9999999")[-1])["steps"]
            for kind in ("gas", "value", "jump", "halt", "mem", "cost"):
                for at in (0, 63, 64, 65, steps // 2, steps - 8):
                    fault = f"guillotine-lean:{kind}:{at}"
                    for method in ("stream", "digest"):
                        with self.subTest((name, method, fault)):
                            code, report, truth = self.find(path, method, fault)
                            if truth is None and kind != "cost":
                                self.assertEqual(code, 0)
                            elif kind == "cost" and method == "digest":
                                self.assertEqual(code, 0)      # documented blind spot
                            elif kind == "mem" and method == "stream":
                                # Seen late at a load or in the output; a dead store is invisible.
                                if code:
                                    self.assertGreaterEqual(report["culprit"]["step"], truth)
                            else:
                                self.assertEqual(code, 1, report)
                                self.assertEqual(report["culprit"]["step"], truth, report)

    def test_caller_overcharge_is_blamed_on_the_call(self):
        """The trace shows the caller's gas again only after the callee returns,
        provided the call asks for less gas than the 63/64 cap."""
        path = self.dir / "roomy.json"
        path.write_text(json.dumps(workloads.calls(400)))
        call = [json.loads(r) for r in self.run_engine(path, "--trace", "-")][:-1]
        at = [r["step"] for r in call if r["opName"] == "STATICCALL"][1]
        blamed = {m: self.find(path, m, f"guillotine-lean:gas:{at}")[1]["culprit"]["step"] for m in ("stream", "digest")}
        self.assertEqual(blamed["digest"], at)
        self.assertGreater(blamed["stream"], at)

    def test_failures_are_not_agreement(self):
        for script, expected in (("exit 3", 2), ("echo '10 0'; exit 0", 2), ("echo garbage; exit 0", 2)):
            broken = self.dir / "broken"
            broken.write_text(f"#!/bin/sh\n{script}\n")
            broken.chmod(0o755)
            for method in ("stream", "digest"):
                with self.subTest((script, method)):
                    self.assertEqual(self.find(self.paths["product"], method, right=str(broken))[0], expected)
        with self.subTest("nondeterministic digest"):
            liar = self.dir / "liar"
            liar.write_text(f'#!/bin/sh\ncase "$*" in *--digest*) {self.engine} "$@" | sed "2s/ .*/ 0000000000000000/";; *) exec {self.engine} "$@";; esac\n')
            liar.chmod(0o755)
            code, report, _ = self.find(self.paths["product"], "digest", right=str(liar))
            self.assertEqual(code, 2, report)
            self.assertIn("not deterministic", report["error"])


if __name__ == "__main__":
    unittest.main()
