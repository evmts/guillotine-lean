"""Engineering: the same jump with 12 gas and with 11 gas, followed through the source."""
from kit import *
from model import CODE, jump_trace

RUN = {(t, g): jump_trace(CODE, g, t) for t in ("adaptive", "tier1") for g in (12, 11)}
OPS = [("60 03", "PUSH1 3", 0), ("56", "JUMP", 2), ("5b", "JUMPDEST", 3), ("00", "STOP", 4)]


def opening(c):
    c.text(60, 200, "One gas apart", 76, "bold")
    c.text(62, 248, "guillotine-lean, an Ethereum interpreter in Lean 4", 25, color=MUTED)
    for i, (g, word, col) in enumerate(((12, "succeeds", TEAL), (11, "fails", RED))):
        a, y = c.k(0, 1.0 + i * 0.7), 350 + i * 96
        c.box(60, y - 48, 60 + 1160 * a, y + 24, CARD, 1 if a else 0, outline=LINE)
        c.text(84, y, "6003565b00", 32, "mono", a=a, bg=CARD)
        c.text(400, y, f"{g} gas", 32, "semi", a=a, bg=CARD)
        c.text(640, y, word, 32, "semi", col, c.k(1, i * 0.6), CARD)
    c.source(f"evmts/guillotine-lean at commit {SHA7}")


def request(c):
    c.title("The request is five bytes of contract code")
    for i, (raw, name, pc) in enumerate(OPS):
        a, x = c.k(0, 0.4 + i * 0.6), 60 + i * 296
        c.box(x, 150, x + 272, 262, CARD, a, outline=TEAL if name == "JUMPDEST" else LINE)
        c.text(x + 20, 204, raw, 36, "monob", a=a, bg=CARD)
        c.text(x + 20, 240, name, 21, "sans", MUTED, a, CARD)
        c.text(x + 252, 184, f"byte {pc}", 17, "sans", MUTED, a, CARD, "rs")
    lines, first, cite = excerpt("test", 4)
    a = c.k(1)
    c.code(60, 316, 1160, lines, first, 20, a, hl=(0, 1) if c.k(1, 1.6) < 1 else (2, 3))
    c.text(60, 520, "The four modes: reference, Tier 0, Tier 1 and adaptive.", 22, a=c.k(1, 1))
    c.source(cite)


NODES = [("execute", "Tests.lean:16", "makes one account holding the code"),
         ("invokeTx", "GuillotineSpec/Evm.lean:448", "builds the frame: code, gas, caller"),
         ("runLoop", "GuillotineSpec/Evm.lean:345", "alternates fast batches with single steps"),
         ("Hot.run", "Guillotine/Hot.lean:420", "enters the batched loop"),
         ("arrive", "Guillotine/Analysis.lean:359", "checks and records a jump target")]


def path(c):
    c.title("Six functions carry the request")
    when = [c.k(0, 0.3), c.k(0, 1.3), c.k(0, 2.3), c.k(1, 0.4), c.k(1, 1.8)]
    for i, ((name, where, what), a) in enumerate(zip(NODES, when)):
        y = 146 + i * 88
        c.box(60, y, 900, y + 64, CARD, a, outline=LINE)
        c.text(80, y + 41, name, 25, "monob", TEAL, a, CARD, slide=False)
        c.text(236, y + 28, what, 20, a=a, bg=CARD, slide=False)
        c.text(236, y + 52, where, 16, "mono", MUTED, a, CARD, slide=False)
        if i:
            c.arrow(110, y - 24, 110, y - 4, a=a)
    a = c.k(2, 0.2)
    c.box(960, 306, 1220, 402, PALE_TEAL, a, outline=TEAL)
    c.text(980, 338, "step", 25, "monob", TEAL, a, PALE_TEAL, slide=False)
    c.text(980, 364, "one opcode at a time", 19, "sans", INK, a, PALE_TEAL, slide=False)
    c.text(980, 388, "Evm.lean:304", 16, "mono", MUTED, a, PALE_TEAL, slide=False)
    c.arrow(900, 354, 954, 354, TEAL, c.k(2, 0.5))
    c.source(f"Function names and lines at commit {SHA7}")


def landing(c):
    c.title("arrive decides whether byte 3 is a real landing spot")
    names = [("60", "PUSH1", "covers 1 byte"), ("03", "data", "covers 0"), ("56", "JUMP", "covers 0"), ("5b", "JUMPDEST", "target")]
    for i, (raw, name, note) in enumerate(names):
        x, tgt = 60 + i * 180, i == 3
        c.box(x, 156, x + 160, 270, PALE_TEAL if tgt else CARD, outline=TEAL if tgt else LINE)
        b = PALE_TEAL if tgt else CARD
        c.text(x + 16, 200, raw, 30, "monob", bg=b)
        c.text(x + 144, 196, str(i), 18, "sans", MUTED, bg=b, anchor="rs")
        c.text(x + 16, 228, name, 18, bg=b)
        c.text(x + 16, 254, note, 17, "sans", TEAL, 1 if tgt else c.k(1, 0.4 + (2 - i) * 0.6), b)
    a = c.k(2, 0.2)
    c.text(810, 182, "tag byte for byte 3", 20, "sans", MUTED)
    for i, bit in enumerate("10000001"):
        x, on = 810 + i * 51, bit == "1" and a > 0.5
        c.box(x, 200, x + 45, 250, TEAL if on else CARD, outline=TEAL if on else LINE, r=5)
        c.text(x + 22, 235, bit if a > 0.5 else "0", 24, "monob", "#FFFFFF" if on else MUTED, bg=TEAL if on else CARD, anchor="ms")
    c.text(810, 282, "proven", 19, "semi", TEAL, a)
    c.text(1212, 282, "1 visit", 19, "semi", TEAL, a, anchor="rs")
    lines, first, cite = excerpt("arrive", 2)
    hl = (0,) if c.k(2) <= 0 else (7,)
    c.code(60, 312, 1160, lines, first, 18, hl=hl if c.k(1) > 0 else ())
    c.source(cite)


def gas(c):
    c.title("Gas left after each instruction", "Adaptive mode, computed by a Python model of the source")
    x0, y0, dx, sy = 130, 420, 210, 20
    for g in (0, 4, 8, 12):
        c.line(x0, y0 - g * sy, x0 + 3 * dx, y0 - g * sy, LINE, width=1)
        c.text(x0 - 16, y0 - g * sy + 7, str(g), 20, color=MUTED, anchor="rs")
    for i, n in enumerate(("start", "PUSH1 −3", "JUMP −8", "JUMPDEST −1")):
        c.text(x0 + i * dx, y0 + 36, n, 19, "sans", INK, anchor="ms")
    for g, col, cue in ((12, TEAL, 0), (11, RED, 1)):
        ok, _, steps, _ = RUN["adaptive", g]
        pts = [g] + [s[2] for s in steps if not s[0].startswith("OUT")]
        for i in range(len(pts) - 1):
            a = c.k(cue, 0.4 + i * 0.8, 0.7)
            c.line(x0 + i * dx, y0 - pts[i] * sy, x0 + (i + 1) * dx, y0 - pts[i + 1] * sy, col, a, 4)
        for i, p in enumerate(pts):
            if c.k(cue, 0.4 + (i - 1) * 0.8 + 0.6, 0.1) > 0 or i == 0 and c.k(cue) > 0:
                x, y = x0 + i * dx, y0 - p * sy
                c.d.ellipse((x - 7, y - 7, x + 7, y + 7), fill=rgb(col), outline=rgb(PAPER), width=2)
    a, b = c.k(0, 2.4), c.k(1, 2.0)
    for y, col, pale, al, head, note in ((196, TEAL, PALE_TEAL, a, "12 gas: success", "1 left pays the JUMPDEST"),
                                         (306, RED, PALE_RED, b, "11 gas: failure", "0 left, 1 needed")):
        c.box(850, y, 1220, y + 88, pale, al)
        c.text(872, y + 38, head, 25, "semi", col, al, pale)
        c.text(872, y + 68, note, 20, a=al, bg=pale)
    lines, first, cite = excerpt("jumpdest", 2)
    c.code(60, 500, 1160, lines, first, 18, c.k(1, 0.3))
    c.source(cite)


def fused(c):
    c.title("The fast path has to fail in the same place")
    heads = (60, "Mode"), (300, "Loop dispatches at 12 gas"), (880, "12 gas"), (1050, "11 gas")
    for x, h in heads:
        c.text(x, 164, h, 19, "semi", MUTED)
    c.line(60, 178, 1220, 178, LINE, width=2)
    table = (("Adaptive", ["PUSH1", "JUMP", "JUMPDEST"], 1.0), ("Tier 1", ["PUSH1 + JUMP + JUMPDEST"], c.k(0, 1.4)))
    for r, (mode, parts, a) in enumerate(table):
        y, x = 226 + r * 66, 300
        c.text(60, y, mode, 24, "semi", a=a)
        for p in parts:
            w = font("mono", 19).getlength(p) + 28
            c.box(x, y - 30, x + w, y + 12, PALE_TEAL, a, outline=TEAL)
            c.text(x + 14, y - 2, p, 19, "mono", a=a, bg=PALE_TEAL, slide=False)
            x += w + 12
        v = c.k(2, 0.2 + r * 0.5) if r else c.k(0)
        c.text(880, y, "success", 23, "semi", TEAL, v)
        c.text(1050, y, "failure", 23, "semi", RED, v)
    lines, first, cite = excerpt("jump", 2)
    c.code(60, 344, 1160, lines, first, 18, hl=() if c.k(1) <= 0 else (1,) if c.k(2) <= 0 else (2,))
    c.text(60, 506, "With gas left: skip past the JUMPDEST and charge 1.", 22, a=c.k(1, 1.2))
    c.text(60, 544, "With none left: stay on the JUMPDEST, where the run fails.", 22, a=c.k(2, 0.4))
    c.source(cite + ". Dispatches from the Python model.")


def proof(c):
    c.title("What is proved, and what is tested")
    lines, first, cite = excerpt("theorem", 0)
    c.code(60, 126, 1160, lines, first, 19, hl=(4, 5) if c.k(0, 1.4) > 0 else ())
    cols = ((60, "Proved in Lean", TEAL, ["Jumps taken by jumpTo land on a", "real JUMPDEST at the asked byte"], c.k(0, 2)),
            (450, "Tested only", AMBER, ["Fused handler bodies and", "the full interpreter loop"], c.k(1, 0.5)),
            (840, "Not run here", RED, ["The Lean build. Project rules keep", "builds in its own containers"], c.k(2, 0.8)))
    for x, h, col, body, a in cols:
        c.box(x, 372, x + 370, 516, CARD, a, outline=LINE)
        c.text(x + 20, 412, h, 25, "semi", col, a, CARD)
        for i, l in enumerate(body):
            c.text(x + 20, 450 + i * 30, l, 20, a=a, bg=CARD)
    c.source(cite + "; README.md, Proofs section")


SCENES = [
    Scene(opening, "Two runs of the same five bytes. One gets 12 gas, the other gets 11.",
          "The first succeeds and the second fails. Here is why."),
    Scene(request, "The bytes push 3, jump there, land on a JUMPDEST and stop.",
          "Tests.lean runs them in four modes. It expects success at 12 gas and failure at 11."),
    Scene(path, "The test calls invokeTx, which builds a frame and hands it to runLoop.",
          "runLoop calls Hot.run, a batched loop. Its first visit to a jump target goes to arrive.",
          "Whatever the batched loop declines goes to step."),
    Scene(landing, "At the jump, the tag table has no record for byte 3, so arrive checks it.",
          "No earlier byte is a PUSH long enough to cover byte 3, so the landing is valid.",
          "arrive stores 0x81 for that byte: proven, visited once."),
    Scene(gas, "PUSH1 costs 3, JUMP costs 8 and JUMPDEST costs 1. Twelve gas pays for all three.",
          "With 11, the run reaches the JUMPDEST with nothing left, and it fails."),
    Scene(fused, "Tier 1 compiles the code first, so one dispatch can do all three instructions.",
          "It may swallow the JUMPDEST only when there is gas left to pay for it.",
          "With 11 gas it stops on the JUMPDEST, so both modes give the same answer."),
    Scene(proof, "A theorem covers the single-step jump: it can only land on a real JUMPDEST.",
          "The README says the fused handlers have no proof yet. Tests cover those.",
          "The gas values here come from a Python model. We did not run the Lean build."),
]
