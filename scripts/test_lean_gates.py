#!/usr/bin/env python3
"""Prove-it-can-fail negative gate tests for evmts/guillotine-lean.

Implements the Trail of Bits `writing-lean-proofs` ("Prove it can fail")
requirement inside the Cloudflare Container: injects deliberate soundness
bypasses and Lean 4.35 linter violations into temporary `.lean` files and
asserts that Guillotine's actual Lean 4.35 kernel + linter stack REJECTS
every violation while ACCEPTING a clean near-miss proof.
"""

from __future__ import annotations

import os
import pathlib
import re
import subprocess
import tempfile
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent

AUDITOR = "import GuillotineLint.AxiomCheck\n"
CHECK_CURRENT = """
run_cmd do
  let env ← Lean.getEnv
  discard <| GuillotineLint.audit [env.mainModule] [] 1 0
"""


def lake_flags():
    lakefile = (REPO_ROOT / "lakefile.lean").read_text()
    options = lakefile.split("leanOptions := #[", 1)[1].split("]", 1)[0]
    pairs = re.findall(r"⟨`([\w.]+),\s*(true|false)⟩", options)
    if not pairs or len(pairs) != options.count("⟨") or ("warningAsError", "true") not in pairs:
        raise ValueError("cannot extract the package's Lean options")
    return [f"-D{key}={value}" for key, value in pairs]


class TestLeanGatesCanFail(unittest.TestCase):
    lean_bin: str
    lean_env: dict[str, str]

    @classmethod
    def setUpClass(cls) -> None:
        probe = subprocess.run(
            [
                "lake",
                "env",
                "python3",
                "-c",
                "import os, shutil; print(shutil.which('lean')); print(os.environ['LEAN_PATH'])",
            ],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            check=True,
        )
        lines = [l.strip() for l in probe.stdout.splitlines() if l.strip()]
        cls.lean_bin = lines[-2]
        cls.lean_env = os.environ.copy()
        cls.lean_env["LEAN_PATH"] = lines[-1]

    def run_lean(self, src: str) -> subprocess.CompletedProcess[str]:
        with tempfile.NamedTemporaryFile(
            "w", suffix=".lean", dir=REPO_ROOT, delete=False, encoding="utf-8"
        ) as tf:
            tf.write(src)
            tmp = tf.name
        try:
            return subprocess.run(
                [self.lean_bin, *lake_flags(), tmp],
                cwd=REPO_ROOT,
                env=self.lean_env,
                capture_output=True,
                text=True,
            )
        finally:
            os.unlink(tmp)

    def test_01_rejects_direct_sorry(self) -> None:
        res = self.run_lean(
            AUDITOR
            + """
theorem bad_sorry : 1 = 2 := by sorry
""" + CHECK_CURRENT
        )
        self.assertNotEqual(res.returncode, 0)
        self.assertIn("sorryAx", res.stdout + res.stderr)

    def test_02_rejects_transitive_sorry_helper(self) -> None:
        res = self.run_lean(
            AUDITOR
            + """
private theorem helper_hole : 1 = 2 := by sorry
theorem main_using_hole : 1 = 2 := helper_hole
""" + CHECK_CURRENT
        )
        self.assertNotEqual(res.returncode, 0)
        self.assertIn("sorryAx", res.stdout + res.stderr)
        self.assertIn("main_using_hole: non-standard axioms", res.stdout + res.stderr)
        self.assertIn("helper_hole: non-standard axioms", res.stdout + res.stderr)

    def test_03_rejects_custom_axiom(self) -> None:
        res = self.run_lean(
            AUDITOR
            + """
axiom bad_ax : 1 = 2
theorem uses_bad_ax : 1 = 2 := bad_ax
""" + CHECK_CURRENT
        )
        self.assertNotEqual(res.returncode, 0)
        self.assertIn("forbidden custom axiom declaration", res.stdout + res.stderr)

    def test_04_rejects_native_decide(self) -> None:
        res = self.run_lean(
            AUDITOR
            + """
theorem bad_native : 2 + 2 = 4 := by native_decide
""" + CHECK_CURRENT
        )
        self.assertNotEqual(res.returncode, 0)
        out = res.stdout + res.stderr
        self.assertIn("non-standard axioms", out)
        self.assertTrue(
            "Lean.ofReduceBool" in out or "native_decide" in out,
            f"expected native_decide/ofReduceBool axiom diagnostic, got:\n{out}",
        )

    def test_05_rejects_bv_decide(self) -> None:
        res = self.run_lean(
            """import Std.Tactic.BVDecide
"""
            + AUDITOR
            + """
theorem bad_bv (x y : BitVec 8) : x + y = (x ^^^ y) + ((x &&& y) <<< 1) := by bv_decide
""" + CHECK_CURRENT
        )
        self.assertNotEqual(res.returncode, 0)
        self.assertIn("non-standard axioms", res.stdout + res.stderr)

    def test_06_rejects_deprecated_dif_pos(self) -> None:
        res = self.run_lean(
            """
theorem bad_dif_pos (h : True) : (if _ : True then 1 else 2) = 1 := by
  rw [dif_pos h]
"""
        )
        self.assertNotEqual(res.returncode, 0)
        self.assertIn("dif_pos", res.stdout + res.stderr)

    def test_07_rejects_unused_simp_arg(self) -> None:
        res = self.run_lean(
            """
theorem bad_unused_simp (x : Nat) : x + 0 = x := by
  simp [Nat.mul_one]
"""
        )
        self.assertNotEqual(res.returncode, 0)
        self.assertIn("This simp argument is unused", res.stdout + res.stderr)

    def test_08_rejects_unreachable_tactic(self) -> None:
        res = self.run_lean(
            """
theorem bad_unreachable (x : Nat) : x = x := by
  rfl <;> omega
"""
        )
        self.assertNotEqual(res.returncode, 0)
        self.assertIn("this tactic is never executed", res.stdout + res.stderr)

    def test_09_rejects_unused_variable(self) -> None:
        res = self.run_lean(
            """
theorem bad_unused_var (x unusedArg : Nat) : x = x := rfl
"""
        )
        self.assertNotEqual(res.returncode, 0)
        out = res.stdout + res.stderr
        self.assertIn("unusedArg", out)
        self.assertIn("linter.unusedVariables", out)

    def test_10_accepts_clean_near_miss_proof(self) -> None:
        res = self.run_lean(
            AUDITOR
            + """
/-- Clean kernel proof mentioning sorry, bv_decide, and native_decide only in docs. -/
theorem clean_near_miss (x : BitVec 8) : (x &&& x) = x := by
  ext i hi
  simp

""" + CHECK_CURRENT
        )
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        self.assertEqual((res.stdout + res.stderr).strip(), "")

    def test_inventory(self):
        files = [REPO_ROOT / "Guillotine.lean"]
        for folder in ("Guillotine", "GuillotineSpec"):
            files.extend((REPO_ROOT / folder).rglob("*.lean"))
        expected = {".".join(p.relative_to(REPO_ROOT).with_suffix("").parts) for p in files}
        manifest = (REPO_ROOT / "GuillotineLint/Modules.lean").read_text()
        self.assertEqual(set(re.findall(r"^import (\S+)", manifest, re.M)), expected)
        checker = (REPO_ROOT / "GuillotineLint/AxiomCheck.lean").read_text()
        required = checker.split("def requiredModules", 1)[1].split("]", 1)[0]
        self.assertEqual(set(re.findall(r"`([\w.]+)", required)), expected)

    def test_omitted_production_module(self):
        manifest = (REPO_ROOT / "GuillotineLint/Modules.lean").read_text()
        incomplete = manifest.replace("import Guillotine.Trace\n", "")
        res = self.run_lean(AUDITOR + incomplete + "\n#guillotine_lean_axiom_audit\n")
        self.assertNotEqual(res.returncode, 0)
        self.assertIn("required module `Guillotine.Trace` is not loaded", res.stdout + res.stderr)

    def test_imported_declaration_by_module_not_namespace(self):
        with tempfile.TemporaryDirectory(dir=REPO_ROOT) as folder:
            root = pathlib.Path(folder)
            (root / "Probe.lean").write_text(
                "namespace Unrelated\naxiom forbidden : True\ndef control := 7\nend Unrelated\n"
            )
            (root / "Check.lean").write_text(AUDITOR + "import Probe\n#audit_executable Probe\n")
            env = self.lean_env.copy()
            paths = [str(REPO_ROOT / p) for p in env["LEAN_PATH"].split(os.pathsep) if p]
            env["LEAN_PATH"] = os.pathsep.join([folder, *paths])
            lean = [self.lean_bin, *lake_flags()]
            subprocess.run([*lean, "-o", "Probe.olean", "Probe.lean"], cwd=root, env=env, check=True)
            res = subprocess.run([*lean, "Check.lean"], cwd=root, env=env, capture_output=True, text=True)
        self.assertNotEqual(res.returncode, 0)
        self.assertIn("Unrelated.forbidden: forbidden custom axiom declaration", res.stdout + res.stderr)

    def test_missing_flagship(self):
        res = self.run_lean(AUDITOR + """
def flagship : Nat := 0
run_cmd do
  let env ← Lean.getEnv
  discard <| GuillotineLint.audit [env.mainModule] [`flagship] 0 0
""")
        self.assertNotEqual(res.returncode, 0)
        self.assertIn("flagship theorem `flagship` is missing", res.stdout + res.stderr)


if __name__ == "__main__":
    unittest.main()
