"""Product: a real run of the proof hygiene gate, including a fake proof it must reject."""
from kit import *

T = json.loads((HERE / "data/transcript.json").read_text(encoding="utf-8"))
RUN = {r["label"]: r for r in T["runs"]}
DEMO = "Guillotine/Demo.lean"


def opening(c):
    c.text(60, 200, "Can the gate catch", 72, "bold")
    c.text(60, 284, "a fake proof?", 72, "bold")
    c.text(62, 336, "guillotine-lean, a hands-on check in four runs", 25, color=MUTED)
    lines = ["theorem demo : 1 + 1 = 3 := by", "  sorry"]
    c.code(60, 392, 700, lines, 2, 26, c.k(0, 0.8), hl=(1,) if c.k(1, 1.5) > 0 else ())
    c.source(f"evmts/guillotine-lean at commit {SHA7}. Demo theorem written for this video.")


def stages(c):
    c.title("scripts/check_proofs.sh has four stages")
    rows = (("1", "Scan the Lean source text", "Python only", True), ("2", "Audit axioms with the Lean kernel", "Lean build", False),
            ("3", "Print the axiom summary", "Lean build", False), ("4", "Check that bad Lean files are rejected", "Lean build", False))
    for i, (n, what, need, ran) in enumerate(rows):
        y, a = 178 + i * 84, c.k(0, 0.2 + i * 0.35)
        m = c.k(1, 0.2) if ran else 0
        c.box(60, y - 40, 1220, y + 28, PALE_TEAL if m else CARD, a, outline=TEAL if m else LINE)
        b = PALE_TEAL if m else CARD
        c.text(84, y + 4, n, 30, "bold", TEAL, a, b)
        c.text(130, y + 3, what, 24, a=a, bg=b)
        c.text(700, y + 3, need, 22, color=MUTED, a=a, bg=b)
        c.text(1196, y + 3, "run here" if ran else "not run here", 22, "semi", TEAL if ran else RED,
               c.k(1, 0.2) if ran else c.k(2, 0.2 + i * 0.2), b, "rs")
    c.text(60, 520, "Project rules allow Lean builds only in its own Cloudflare containers.", 22, a=c.k(2, 0.6))
    c.source(f"scripts/check_proofs.sh, lines 9–20, and AGENTS.md, Hard Rules, commit {SHA7}")


def terminal(c, y, run, cue, delay=0.2, hl=False):
    """Type the command, then show the recorded output and exit code."""
    cmd = "$ " + run["cmd"]
    n = 2 + int((len(cmd) - 2) * min(1, max(0, (c.t - c.scene.cues[cue][0] - delay) / 1.2)))
    done = c.k(cue, delay + 1.5, 0.3)
    out = [w for l in run["out"] for w in wrap(l, font("mono", 18), 1120)]
    end = c.code(60, y, 1160, [cmd[:n]] + (out if done > 0 else [""] * len(out)), None, 18,
                 hl=(1,) if hl else ())
    ok = run["exit"] == 0
    c.box(60, end + 14, 250, end + 58, PALE_TEAL if ok else PALE_RED, done)
    c.text(155, end + 44, f"exit code {run['exit']}", 22, "semi", TEAL if ok else RED, done,
           PALE_TEAL if ok else PALE_RED, "ms", slide=False)
    return end + 58


def clean(c):
    c.title("Run 1: the source as published")
    end = terminal(c, 136, RUN["clean"], 0)
    c.text(280, end - 14, "34 Lean files, nothing forbidden", 22, a=c.k(1, 0.2))
    c.text(60, 400, "Some of the words it rejects", 21, "semi", MUTED, c.k(1, 0.6))
    x = 60
    for i, w in enumerate(("sorry", "admit", "axiom", "unsafe", "native_decide")):
        a, wide = c.k(1, 0.7 + i * 0.2), font("mono", 24).getlength(w) + 40
        c.box(x, 420, x + wide, 470, CARD, a, outline=LINE)
        c.text(x + 20, 453, w, 24, "mono", a=a, bg=CARD, slide=False)
        x += wide + 16
    c.text(60, 520, "The project forbids them as ways around a checked proof.", 22, a=c.k(1, 1.8))
    c.source(f"Recorded here with Python {T['python']} on 25 December 2026, source commit {SHA7}. Long lines wrapped to fit.")


def honest(c):
    c.title("Run 2: add an honest proof")
    c.text(60, 134, DEMO, 20, "mono", MUTED)
    c.code(60, 150, 760, T["honest"].splitlines(), 1, 22, hl=(0,) if c.k(1) > 0 else ())
    c.text(850, 192, "The comment says “sorry”,", 21, "semi", a=c.k(1, 0.3))
    c.text(850, 222, "but it is only a comment.", 21, "semi", a=c.k(1, 0.3))
    end = terminal(c, 316, RUN["honest"], 0, 1.4)
    c.text(280, end - 14, "35 files now, still clean", 22, a=c.k(1, 1))
    c.source("Input written for this video. Output recorded from the project's script.")


def fake(c):
    c.title("Run 3: swap in a fake proof")
    c.text(60, 134, DEMO, 20, "mono", MUTED)
    c.code(60, 150, 760, T["fake"].splitlines(), 1, 22, hl=(1, 2))
    c.text(850, 226, "1 + 1 = 3 is false.", 21, "semi", RED, c.k(0, 0.3))
    c.text(850, 256, "sorry tells Lean to accept it.", 21, "semi", RED, c.k(0, 0.6))
    end = terminal(c, 316, RUN["fake"], 1, hl=c.k(2) > 0)
    c.text(280, end - 14, "File, line, rule and advice: Demo.lean, line 3, [sorry]", 22, a=c.k(2, 0.4))
    c.source("Input written for this video. Output recorded from the project's script.")


def verdict(c):
    c.title("How to tell it worked")
    for x, h in ((60, "Run"), (520, "Files"), (680, "Exit code"), (880, "Result")):
        c.text(x, 150, h, 20, "semi", MUTED)
    c.line(60, 166, 1220, 166, LINE, width=2)
    rows = (("Published source", "34", "clean"), ("Honest proof added", "35", "honest"), ("Fake proof", "35", "fake"), ("Honest proof restored", "35", "repaired"))
    for i, (n, files, key) in enumerate(rows):
        y, a, bad = 210 + i * 58, c.k(0, 0.2 + i * 0.4), RUN[key]["exit"]
        if bad:
            c.box(48, y - 34, 1232, y + 18, PALE_RED, a, r=6)
        b, col = (PALE_RED, RED) if bad else (PAPER, TEAL)
        c.text(60, y, n, 24, "semi", a=a, bg=b)
        c.text(520, y, files, 24, a=a, bg=b)
        c.text(680, y, str(bad), 24, "monob", col, a, b)
        c.text(880, y, "rejected" if bad else "accepted", 24, "semi", col, a, b)
    c.text(60, 474, "The script's own unit tests: 4 of 4 passed.", 24, a=c.k(1, 0.3))
    c.source("Recorded output: data/transcript.json. Rerun: capture_product.py")


def limits(c):
    c.title("What this stage cannot tell you")
    c.box(60, 140, 620, 330, CARD, 1, outline=LINE)
    c.text(86, 184, "Stage 1 reads text", 26, "bold", TEAL, bg=CARD)
    for i, l in enumerate(("It finds forbidden words fast.", "It does not check that a proof", "is correct.")):
        c.text(86, 226 + i * 32, l, 23, bg=CARD)
    a = c.k(0, 1.2)
    c.box(660, 140, 1220, 330, CARD, a, outline=LINE)
    c.text(686, 184, "Lean checks the proofs", 26, "bold", TEAL, a, CARD)
    for i, l in enumerate(("Stages 2 to 4 need a Lean build.", "They were not run here.")):
        c.text(686, 226 + i * 32, l, 23, a=a, bg=CARD)
    b = c.k(1, 0.2)
    c.text(60, 392, "The full check, for people with access to the project's containers:", 22, a=b)
    c.code(60, 412, 1160, ["$ ./scripts/cf_run.sh"], None, 24, b)
    c.text(60, 512, "Its helper tool, cfbox, is not in the repository.", 22, color=AMBER, a=c.k(1, 1.2))
    c.source(f"scripts/check_proofs.sh and scripts/cf_run.sh, commit {SHA7}")


SCENES = [
    Scene(opening, "In Lean, the word sorry stands in for a missing proof. By default Lean only warns.",
          "So this project scans for it. We will plant one and see if the scan notices."),
    Scene(stages, "The project's proof check has four stages.",
          "The first is a plain Python script, so we can run it here.",
          "The other three need a Lean build, and we did not run them."),
    Scene(clean, "First, scan the source exactly as published.",
          "It reports 34 files, no violations and exit code 0. That is our baseline."),
    Scene(honest, "Next, add a small true theorem and scan again.",
          "Still exit code 0. The scan skips comments, so the word there does no harm."),
    Scene(fake, "Now claim that 1 + 1 = 3, and use sorry as the proof.",
          "Run the same command.",
          "It fails with exit code 1 and names the file, the line and the rule."),
    Scene(verdict, "Restore the honest proof and it passes again. Only the fake was rejected.",
          "The script's own four unit tests pass too."),
    Scene(limits, "This stage reads text. Whether a proof is correct is for the Lean stages to decide.",
          "Those run through cf_run.sh, which needs the project's own container access."),
]
