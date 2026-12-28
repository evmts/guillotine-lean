#!/usr/bin/env python3
"""Comment- and string-aware Lean 4 proof hygiene linter for evmts/guillotine-lean.

Enforces Trail of Bits `writing-lean-proofs` soundness & hygiene rules:
  - Forbids `sorry`, `admit`, `axiom`, `native_decide`, `decide +native`,
    `bv_decide`, `implemented_by`, `unsafe`, `lcProof`, and `unsafeCast`.
  - Forbids unscoped `set_option` for resource/linter/debug options
    (`maxHeartbeats`, `maxRecDepth`, `linter.*`, `trace.*`, `pp.*`,
    `profiler`, `debug.*`, `exponentiation.threshold`).
  - Requires an adjacent `--` comment on any scoped `maxHeartbeats` or
    `maxRecDepth` override.
  - Forbids stray `#check` / `#print` / `#eval` / `#reduce` / `#whnf`
    commands in library/executable modules (outside `scripts/` and `GuillotineLint/`).
  - Verifies `.agents/skills/writing-lean-proofs` and `skills/writing-lean-proofs`
    remain byte-identical, and that `GuillotineLint/AxiomCheck.lean` exists and is
    wired into `lakefile.lean`.
"""

from __future__ import annotations

import argparse
import dataclasses
import pathlib
import re
import sys
from typing import List, Sequence, Tuple

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent

SOUNDNESS_RULES: Sequence[Tuple[str, re.Pattern[str], str]] = (
    ("sorry", re.compile(r"\bsorry\b"), "close the proof; `sorry` is forbidden"),
    ("admit", re.compile(r"\badmit\b"), "close the proof; `admit` is forbidden"),
    (
        "axiom",
        re.compile(r"^\s*(?:@\[.*\]\s*)?(?:private\s+|protected\s+)?axiom\b"),
        "prove the claim instead of declaring an unproved `axiom`",
    ),
    (
        "native_decide",
        re.compile(r"\bnative_decide\b"),
        "use kernel-checked `decide` instead of trusting compiler execution via `native_decide`",
    ),
    (
        "decide_native",
        re.compile(r"\bdecide\s*\+\s*native\b"),
        "use kernel-checked `decide` instead of `decide +native`",
    ),
    (
        "bv_decide",
        re.compile(r"\bbv_decide\b"),
        "use pure kernel BitVec/omega proofs instead of `bv_decide` (avoids SAT/native axioms)",
    ),
    (
        "implemented_by",
        re.compile(r"\bimplemented_by\b"),
        "remove `@[implemented_by]` override from verified Lean modules",
    ),
    ("unsafe", re.compile(r"\bunsafe\b"), "remove `unsafe` escape hatch"),
    ("lcProof", re.compile(r"\blcProof\b"), "remove `lcProof` escape hatch"),
    ("unsafeCast", re.compile(r"\bunsafeCast\b"), "remove `unsafeCast` escape hatch"),
)

UNSCOPED_OPTION_RE = re.compile(
    r"^\s*set_option\s+(maxHeartbeats|maxRecDepth|linter\.\S+|trace\.\S+|pp\.\S+|profiler|debug\.\S+|exponentiation\.threshold)\b"
)
_OPTION_VALUE = r'(?:"[^"]*"|\S+)'
SCOPED_IN_RE = re.compile(rf"^\s*set_option\s+\S+\s+{_OPTION_VALUE}\s+in\b")
# Also finds a budget chained behind other scoped options on the same line.
SCOPED_BUDGET_RE = re.compile(
    rf"^\s*(?:set_option\s+\S+\s+{_OPTION_VALUE}\s+in\s+)*"
    rf"set_option\s+(?:maxHeartbeats|maxRecDepth)\s+{_OPTION_VALUE}\s+in\b"
)
STRAY_HASH_RE = re.compile(r"^\s*#(?:check|check_failure|print|eval|reduce|whnf)\b")
RAW_STRING_START_RE = re.compile(r'r(#*)"')
CHAR_LITERAL_RE = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|[^\n])|[^\\'\n])'")
# Words are consumed whole so the prime in `h'` never starts a character literal.
IDENT_RE = re.compile(r"\w[\w'!?]*")


@dataclasses.dataclass(frozen=True)
class Finding:
    path: str
    line: int
    rule: str
    message: str


def strip_lean_comments_and_strings(text: str) -> str:
    """Strip nested block comments, line comments, strings, raw strings and character literals while keeping newlines."""
    out: List[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        c = text[i]
        two = text[i : i + 2]
        if depth == 0 and two == "--":
            end = text.find("\n", i)
            end = n if end == -1 else end
            out.append(" " * (end - i))
            i = end
        elif two == "/-":
            depth += 1
            out.append("  ")
            i += 2
        elif depth > 0 and two == "-/":
            depth -= 1
            out.append("  ")
            i += 2
        elif depth > 0:
            out.append("\n" if c == "\n" else " ")
            i += 1
        elif m := RAW_STRING_START_RE.match(text, i):
            close = '"' + m.group(1)
            end = text.find(close, m.end())
            end = n if end == -1 else end + len(close)
            out.append(re.sub(r"[^\n]", " ", text[i:end]))
            i = end
        elif m := CHAR_LITERAL_RE.match(text, i):
            out.append(" " * len(m.group()))
            i = m.end()
        elif m := IDENT_RE.match(text, i):
            out.append(m.group())
            i = m.end()
        elif c == '"':
            out.append('"')
            i += 1
            while i < n and text[i] != '"':
                if text[i] == "\\" and i + 1 < n:
                    out.append("  ")
                    i += 2
                else:
                    out.append("\n" if text[i] == "\n" else " ")
                    i += 1
            if i < n:
                out.append('"')
                i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def _has_adjacent_comment(raw_lines: Sequence[str], line_idx_0: int) -> bool:
    for neighbor in (line_idx_0 - 1, line_idx_0 + 1):
        if 0 <= neighbor < len(raw_lines):
            stripped = raw_lines[neighbor].strip()
            if stripped.startswith("--") or stripped.startswith("/--") or stripped.startswith("/-"):
                return True
    return False


def scan_lean_text(rel_posix: str, raw: str) -> List[Finding]:
    clean = strip_lean_comments_and_strings(raw)
    clean_lines = clean.splitlines()
    raw_lines = raw.splitlines()
    allow_hash = rel_posix.startswith("scripts/") or rel_posix.startswith("GuillotineLint")
    findings: List[Finding] = []

    for line_no, line in enumerate(clean_lines, 1):
        for rule, pat, advice in SOUNDNESS_RULES:
            if pat.search(line):
                findings.append(
                    Finding(
                        path=rel_posix,
                        line=line_no,
                        rule=rule,
                        message=f"{advice} (line: `{line.strip()}`)",
                    )
                )

        m_opt = UNSCOPED_OPTION_RE.search(line)
        if m_opt and not SCOPED_IN_RE.search(line):
            findings.append(
                Finding(
                    path=rel_posix,
                    line=line_no,
                    rule="unscoped_set_option",
                    message=(
                        f"unscoped `set_option {m_opt.group(1)}` is forbidden; "
                        f"remove it or scope with `in` on a single declaration "
                        f"(line: `{line.strip()}`)"
                    ),
                )
            )
        elif SCOPED_BUDGET_RE.search(line):
            if not _has_adjacent_comment(raw_lines, line_no - 1):
                findings.append(
                    Finding(
                        path=rel_posix,
                        line=line_no,
                        rule="undocumented_budget",
                        message=(
                            "scoped `maxHeartbeats` / `maxRecDepth` override requires an "
                            "adjacent `--` comment explaining why and the measured budget "
                            f"(line: `{line.strip()}`)"
                        ),
                    )
                )

        if not allow_hash and STRAY_HASH_RE.search(line):
            findings.append(
                Finding(
                    path=rel_posix,
                    line=line_no,
                    rule="stray_hash_command",
                    message=f"remove stray debugging `#`-command from module (line: `{line.strip()}`)",
                )
            )

    return findings


def check_repo_structure(repo_root: pathlib.Path) -> List[Finding]:
    findings: List[Finding] = []

    axiom_check = repo_root / "GuillotineLint" / "AxiomCheck.lean"
    if not axiom_check.exists():
        findings.append(
            Finding(
                path="GuillotineLint/AxiomCheck.lean",
                line=1,
                rule="axiom_check_missing",
                message="missing repository-wide kernel axiom audit module `GuillotineLint/AxiomCheck.lean`",
            )
        )

    lakefile = repo_root / "lakefile.lean"
    if lakefile.exists():
        lf_text = lakefile.read_text(encoding="utf-8")
        if "lean_lib GuillotineLint" not in lf_text:
            findings.append(
                Finding(
                    path="lakefile.lean",
                    line=1,
                    rule="lint_target_missing",
                    message="`lakefile.lean` must declare `lean_lib GuillotineLint`",
                )
            )
        if "`warningAsError, true" not in lf_text:
            findings.append(
                Finding(
                    path="lakefile.lean",
                    line=1,
                    rule="warning_as_error_missing",
                    message="`lakefile.lean` must enable `warningAsError := true` in `leanOptions`",
                )
            )

    skill_a = repo_root / ".agents" / "skills" / "writing-lean-proofs"
    skill_b = repo_root / "skills" / "writing-lean-proofs"
    if skill_a.is_dir() or skill_b.is_dir():
        if not (skill_a.is_dir() and skill_b.is_dir()):
            findings.append(
                Finding(
                    path=".agents/skills/writing-lean-proofs",
                    line=1,
                    rule="skill_mirror_parity",
                    message="`.agents/skills/writing-lean-proofs` and `skills/writing-lean-proofs` must both exist and match",
                )
            )
        else:
            files_a = {p.relative_to(skill_a).as_posix() for p in skill_a.rglob("*") if p.is_file()}
            files_b = {p.relative_to(skill_b).as_posix() for p in skill_b.rglob("*") if p.is_file()}
            if files_a != files_b:
                findings.append(
                    Finding(
                        path=".agents/skills/writing-lean-proofs",
                        line=1,
                        rule="skill_mirror_parity",
                        message=f"file list differs between `.agents/skills/` and `skills/` mirrors: {sorted(files_a ^ files_b)}",
                    )
                )
            else:
                for rel in sorted(files_a):
                    if (skill_a / rel).read_bytes() != (skill_b / rel).read_bytes():
                        findings.append(
                            Finding(
                                path=f".agents/skills/writing-lean-proofs/{rel}",
                                line=1,
                                rule="skill_mirror_parity",
                                message=f"`skills/writing-lean-proofs/{rel}` drifted from `.agents/skills/writing-lean-proofs/{rel}`",
                            )
                        )

    return findings


def scan_repo(repo_root: pathlib.Path = REPO_ROOT) -> Tuple[int, List[Finding]]:
    findings: List[Finding] = []
    scanned = 0
    for path in sorted(repo_root.rglob("*.lean")):
        if any(part in {".lake", ".git", ".jj"} for part in path.parts):
            continue
        if path.name == "lakefile.lean":
            continue
        scanned += 1
        rel_posix = path.relative_to(repo_root).as_posix()
        raw = path.read_text(encoding="utf-8")
        findings.extend(scan_lean_text(rel_posix, raw))
    findings.extend(check_repo_structure(repo_root))
    return scanned, findings


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Comment-aware Lean 4 proof hygiene linter")
    ap.add_argument("--stats", action="store_true", help="Print scan statistics")
    ap.add_argument("--root", type=pathlib.Path, default=REPO_ROOT, help="Repository root")
    args = ap.parse_args(argv)

    scanned, findings = scan_repo(args.root)
    if findings:
        for f in findings:
            print(f"{f.path}:{f.line}: [{f.rule}] {f.message}", file=sys.stderr)
        print(
            f"lean-hygiene: FAILED ({len(findings)} violation(s) across {scanned} Lean files)",
            file=sys.stderr,
        )
        return 1
    if args.stats:
        print(
            f"lean-hygiene: OK ({scanned} Lean files, 0 sorry/admit/axiom/native_decide/bv_decide/implemented_by/unsafe/unscoped-set_option)"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
