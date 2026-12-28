"""Check the command line diagnostics of both container-built runners."""
from pathlib import Path
import subprocess
import tempfile
import unittest


def run(tool, *args):
    binary = Path(".lake/build/bin") / f"guillotine-lean-{tool}"
    return subprocess.run([binary, *args], capture_output=True, text=True, timeout=20)


class CliArgs(unittest.TestCase):
    def test_eest_errors(self):
        for args, message in [
            (["--dir", "fixtures", "--file", "case.json"], "--dir and --file are mutually exclusive"),
            (["--file", "case.json", "--dir", "fixtures"], "--dir and --file are mutually exclusive"),
            (["--tier", "bogus"], "tier must be adaptive, 0, 1, or reference"),
            (["--threads", "0"], "threads must be between 1 and 256"),
            (["--threads", "257"], "threads must be between 1 and 256"),
            (["--threads", "many"], "invalid thread count"),
            (["--threads"], "missing value for --threads"),
            (["--bogus"], "invalid option --bogus"),
        ]:
            with self.subTest(args=args):
                result = run("eest", *args)
                self.assertEqual(result.returncode, 2)
                self.assertIn(message, result.stderr)
                self.assertIn("--tier adaptive|0|1|reference", result.stderr)

    def test_reference_tier(self):
        with tempfile.TemporaryDirectory() as empty:
            result = run("eest", "--tier", "reference", "--dir", empty)
        # Empty fixture set fails the count check after successful parsing.
        self.assertEqual(result.returncode, 1)
        self.assertIn("files=0", result.stdout)
        self.assertIn("reference", result.stdout)

    def test_bench_errors(self):
        for args, message in [
            (["--help"], "unknown option --help"),
            (["--mode"], "missing value for --mode"),
            (["--bogus", "3"], "unknown option --bogus"),
            (["--bogus", "text"], "unknown option --bogus"),
            (["--bogus", "10000001"], "unknown option --bogus"),
            (["--warmup", "text"], "invalid value for --warmup"),
            (["--target-ms", "10000001"], "--target-ms exceeds 10000000"),
        ]:
            with self.subTest(args=args):
                result = run("bench", *args)
                self.assertEqual(result.returncode, 2)
                self.assertIn(message, result.stderr)
