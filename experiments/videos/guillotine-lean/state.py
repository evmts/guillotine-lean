"""State: what is known, dated and sourced, about guillotine-lean, and what is unavailable."""
import math
from kit import *

REG = json.loads((HERE / "data/registry.json").read_text())
ASOF = "25 December 2026"


def opening(c):
    c.text(60, 230, "Passes its tests,", 76, "bold")
    c.text(60, 316, "still 5× slower than Zig", 76, "bold", a=c.k(0, 1.2))
    c.text(62, 376, "guillotine-lean, an Ethereum interpreter in Lean 4", 25, color=MUTED)
    c.text(62, 424, f"State of the project on {ASOF}", 25, color=MUTED, a=c.k(1))
    c.source(f"evmts/guillotine-lean, main at {SHA7}, dated 6 December 2026. Speed: median warm workload, BENCHMARKS.md")


def conformance(c):
    c.title("Every official state test passes, by the project's own count")
    for i, (mode, passed, failed) in enumerate(SRC["modes"]):
        y, a = 196 + i * 72, c.k(0, 0.3 + i * 0.3, 0.9)
        c.text(60, y, mode, 24, "semi")
        c.box(290, y - 27, 1000, y + 9, "#E6E2D8", r=4)
        if a > 0.02:
            c.box(290, y - 27, 290 + 710 * a, y + 9, TEAL, r=4)
        c.text(1020, y, f"{passed} / {passed}", 23, "semi", a=c.k(0, 1 + i * 0.3))
    c.text(60, 506, "Ethereum execution-spec state tests, tests@v21.0.3, Frontier to Osaka", 22, a=c.k(0, 1.5))
    c.text(60, 546, "Reported by the project from its own container run. Not repeated for this video.", 22, "semi", AMBER, c.k(1, 0.2))
    c.source(f"README.md, Verification table, commit {SHA7}, 6 December 2026")


LO, HI = 0.0015, 1.1  # log axis; the slowest "before" workload is at 0.0018


def xpos(r):
    return 190 + 1020 * math.log(r / LO) / math.log(HI / LO)


def swarm(vals):
    """Stack dots that would overlap; returns a row offset per value."""
    placed, out = [], {}
    for i, v in sorted(enumerate(vals), key=lambda p: p[1]):
        x, k = xpos(v), 0
        while any(kk == k and abs(x - xx) < 13 for xx, kk in placed):
            k = -k if k > 0 else -k + 1
        placed.append((x, k))
        out[i] = k * 12
    return [out[i] for i in range(len(vals))]


BANDS = []
for z, b, n, mode, base in ((1, 2, 3, "warm", 250), (4, 5, 6, "cold", 446)):
    before, after = [r[z] / r[b] for r in SRC["rows"]], [r[z] / r[n] for r in SRC["rows"]]
    BANDS.append((mode, base, before, after, swarm(before), swarm(after)))


def speed(c):
    c.title("One release brought the median closer to Zig",
            "Each dot is one of 45 workloads. Position is speed relative to the Zig interpreter, log scale.")
    for r in (0.002, 0.01, 0.05, 0.25, 1.0):
        x = round(xpos(r))
        c.line(x, 160, x, 536, RED if r == 0.25 else LINE, width=2 if r == 0.25 else 1)
        c.text(x, 562, f"{r:g}×", 19, "semi" if r == 0.25 else "sans", RED if r == 0.25 else MUTED, anchor="ms")
    c.text(round(xpos(0.25)) + 8, 176, "target 0.25×", 18, "semi", RED, c.k(2), slide=False)
    c.text(round(xpos(1.0)) - 8, 176, "Zig", 18, color=MUTED, anchor="rs")
    for (mode, base, before, after, sb, sa), cue in zip(BANDS, (0, 1)):
        m = c.k(cue, 1.0, 1.4)
        c.text(60, base + 4, mode.capitalize(), 26, "semi")
        c.text(60, base + 34, "before" if m < 0.5 else "after", 20, color=MUTED if m < 0.5 else TEAL)
        for r0, r1, k0, k1 in zip(before, after, sb, sa):
            x, y = xpos(r0) + (xpos(r1) - xpos(r0)) * m, base + k0 + (k1 - k0) * m
            c.d.ellipse((x - 6, y - 6, x + 6, y + 6), fill=mix(TEAL, "#8A8F9B", m), outline=rgb(PAPER))
        lo, hi = SRC["medians"][mode]
        x = xpos(lo) + (xpos(hi) - xpos(lo)) * m
        c.line(x, base - 62, x, base + 62, INK, width=3)
        c.text(x - 8, base - 50, f"median {hi if m > 0.5 else lo:.3f}×", 18, "semi", anchor="rs", slide=False)
    c.source(f"BENCHMARKS.md, before-and-after table, commit {SHA7}, 6 December 2026. Medians recomputed from the 45 rows.")


def workflow(c):
    c.title("Its stated job is to help another project")
    c.box(60, 170, 480, 350, PALE_TEAL, outline=TEAL)
    c.text(84, 216, "guillotine-lean", 28, "bold", bg=PALE_TEAL)
    c.text(84, 256, "Lean 4 testbed", 22, bg=PALE_TEAL)
    c.text(84, 290, f"{SRC['theorems']['public']} public theorems", 22, bg=PALE_TEAL)
    c.text(84, 324, "MIT licence, open to forks", 22, bg=PALE_TEAL)
    c.box(800, 170, 1220, 350, CARD, outline=LINE)
    c.text(824, 216, "guillotine", 28, "bold", bg=CARD)
    c.text(824, 256, "the official Zig interpreter", 22, bg=CARD)
    c.text(824, 290, "v0.1.1, beta", 22, bg=CARD)
    c.arrow(490, 230, 788, 230, TEAL, c.k(0, 0.8, 0.8))
    c.text(640, 214, "lessons for", 20, "semi", TEAL, c.k(0, 1.2), anchor="ms")
    c.arrow(790, 300, 494, 300, INK, c.k(1, 0.3, 0.8))
    c.text(640, 330, "reference results", 20, "semi", a=c.k(1, 0.7), anchor="ms")
    c.text(60, 430, "90 of 90", 46, "bold", TEAL, c.k(1, 1))
    c.text(270, 430, "benchmark runs matched Zig on success, gas used and output bytes.", 24, a=c.k(1, 1.2))
    c.text(60, 490, "The README names no outside user, integration or deployment.", 24, "semi", AMBER, c.k(2))
    c.source(f"README.md and BENCHMARKS.md at {SHA7}; evmts/guillotine README.md, read {ASOF}. 73 counted from source.")


def unavailable(c):
    c.title("What could not be measured", f"Checked {ASOF}")
    rows = (("Stars, forks, contributors", "The GitHub API was blocked in our sandbox"),
            ("Commit and release history", "Same block, so no growth curve"),
            ("Users", "No figure in the README or the benchmark notes"),
            ("Downloads", "The README names no published package"))
    for i, (what, why) in enumerate(rows):
        y, a = 206 + i * 84, c.k(0, 0.3 + i * 0.45)
        c.line(60, y + 34, 1220, y + 34, LINE, width=1)
        c.text(60, y, what, 25, "semi", a=a)
        c.text(440, y, "unavailable", 25, "semi", RED, a)
        c.text(630, y, why, 22, color=MUTED, a=a)
    c.source("Blocked api.github.com requests and README.md. Missing figures are left missing, not estimated.")


def field(c):
    c.title("The field it sits in")
    top = REG["crates"][0]["downloads"]
    c.text(60, 146, "Rust interpreters, all-time crates.io downloads", 21, "semi", MUTED)
    for i, cr in enumerate(REG["crates"]):
        y, a = 190 + i * 56, c.k(0, 0.4 + i * 0.4, 0.9)
        c.text(60, y, cr["name"], 24, "monob")
        w = 760 * cr["downloads"] / top
        if a > 0.02:
            c.box(170, y - 25, 170 + w * a, y + 9, TEAL, r=4)
        c.text(170 + w + 16, y, f"{cr['downloads'] / 1e6:.1f} million", 23, "semi", a=c.k(0, 1.1 + i * 0.4))
    c.text(60, 292, "Downloads count registry requests. They are not a count of users.", 20, color=MUTED, a=c.k(0, 2))
    c.text(60, 360, "Formal models of the same machine", 21, "semi", MUTED, c.k(1))
    for i, (n, l, s) in enumerate((("EVMYulLean", "Lean 4", "formal model of EVM and Yul; “work in progress”"),
                                   ("KEVM", "K", "model of the EVM in the K framework"),
                                   ("guillotine-lean", "Lean 4", "interpreter with theorems about its parts"))):
        y, a = 408 + i * 52, c.k(1, 0.4 + i * 0.6)
        c.text(60, y, n, 24, "semi", TEAL if i == 2 else INK, a)
        c.text(310, y, l, 22, color=MUTED, a=a)
        c.text(440, y, s, 22, a=a)
    c.source(f"crates.io API, NethermindEth/EVMYulLean and runtimeverification/evm-semantics READMEs, all read {ASOF}")


def closing(c):
    c.title("What to watch next")
    items = (("Storage", "The review's next step moves SLOAD, SSTORE, TLOAD and TSTORE into the fast loop."),
             ("Speed", "Reaching the missed 0.25× target, now at 0.200× warm and 0.161× cold."),
             ("Adoption", "A first named outside user. None is documented today."))
    for i, (h, s) in enumerate(items):
        y, a = 200 + i * 116, c.k(0, 0.2 + i * 0.7)
        c.box(60, y - 46, 1220, y + 50, CARD, a, outline=LINE)
        c.text(86, y + 10, h, 28, "bold", TEAL, a, CARD)
        c.text(260, y + 9, s, 22, a=a, bg=CARD)
    c.source(f"PERF_REVIEW.md, Next action, and README.md at {SHA7}")


SLOW = SRC["slower"]["warm"]
SCENES = [
    Scene(opening, "guillotine-lean runs Ethereum contracts in Lean 4, a language for checked proofs.",
          "This is where it stands on 25 December 2026."),
    Scene(conformance, "The project reports 66,652 state tests passing in each of four execution modes.",
          "Those results come from its own containers. We did not repeat them."),
    Scene(speed, "One release raised the median warm speed from 0.116 to 0.200 of the Zig original.",
          "Cold starts improved more, from 0.056 to 0.161.",
          f"Both missed the review's 0.25 target, and {SLOW} of the 45 warm workloads got slower."),
    Scene(workflow, "The README gives it one main purpose: a testbed for improving the Zig version.",
          "Zig supplies the reference results, and all 90 benchmark runs matched.",
          "No outside user is named."),
    Scene(unavailable, "Stars, contributors, history, users and downloads are all unavailable to us.",),
    Scene(field, "The established Rust engine, revm, has 12.2 million downloads on crates.io.",
          "Closer relatives are formal models: EVMYulLean, also in Lean, and KEVM."),
    Scene(closing, "Watch for faster storage, the 0.25 target, and a first named user."),
]
