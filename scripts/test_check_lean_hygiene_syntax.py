"""Regression tests for literals, attributed axioms and same-line scoped options."""
import unittest

if __package__:
    from .check_lean_hygiene import scan_lean_text
else:
    from check_lean_hygiene import scan_lean_text


def rules(source):
    return [(f.rule, f.line) for f in scan_lean_text("Guillotine/Example.lean", source)]


class LiteralTests(unittest.TestCase):
    def test_code_after_literal_is_scanned(self):
        for literal in ("'\"'", r"'\"'", r"'\''", r"'\u0022'", r'r"\"', 'r#"a"b"#'):
            with self.subTest(literal=literal):
                source = f"def x := {literal}\n@[implemented_by fast] def slow : Nat := 0\n"
                self.assertEqual(rules(source), [("implemented_by", 2)])

    def test_string_after_char_literal_is_ignored(self):
        self.assertEqual(rules("def x := ('\"', \"sorry\")\n"), [])

    def test_identifier_primes_are_not_literals(self):
        self.assertEqual(rules("def x := f h' \"sorry\" h''\n"), [])
        self.assertEqual(
            rules("def x := f h' '\"'\n@[implemented_by fast] def slow : Nat := 0\n"),
            [("implemented_by", 2)],
        )


class AxiomTests(unittest.TestCase):
    def test_attributed_axioms_are_reported(self):
        for prefix in ("@[simp] ", "@[simp] private ", "@[simp, foo [1]] @[bar] protected "):
            with self.subTest(prefix=prefix):
                self.assertEqual(rules(f"{prefix}axiom bad : 1 = 2\n"), [("axiom", 1)])

    def test_axiom_prefixed_identifier_is_clean(self):
        self.assertEqual(rules("@[simp] def axiomCount : Nat := 0\n"), [])


class ScopedOptionTests(unittest.TestCase):
    BUDGET = "set_option maxHeartbeats 400000"
    THEOREM = "theorem t : True := trivial"

    def test_documented_same_line_scope_is_clean(self):
        self.assertEqual(rules(f"-- measured budget: 300000\n{self.BUDGET} in {self.THEOREM}\n"), [])

    def test_undocumented_same_line_scope_needs_comment(self):
        for prefix in ("", "set_option linter.unusedVariables false in "):
            with self.subTest(prefix=prefix):
                source = f"{prefix}{self.BUDGET} in {self.THEOREM}\n"
                self.assertEqual(rules(source), [("undocumented_budget", 1)])

    def test_missing_in_is_unscoped(self):
        self.assertEqual(rules(f"{self.BUDGET}\n{self.THEOREM}\n"), [("unscoped_set_option", 1)])


if __name__ == "__main__":
    unittest.main()
