"""Drawing kit: colours, fonts, timed scenes and a canvas that records text boxes."""
import functools, json, pathlib, re, subprocess
from PIL import Image, ImageDraw, ImageFont

W, H, FPS = 1280, 720, 24
HERE = pathlib.Path(__file__).parent
SRC = json.loads((HERE / "data/source.json").read_text(encoding="utf-8"))
SHA7 = SRC["sha"][:7]

PAPER, INK, MUTED, LINE = "#F6F4EF", "#1B2230", "#5A6170", "#CFCBC0"
TEAL, RED, AMBER = "#0B6B6B", "#B3281E", "#9A5B00"
PALE_TEAL, PALE_RED, CARD = "#DCEBE8", "#F6DEDA", "#FFFFFF"
CODE_BG, CODE_FG, CODE_DIM, CODE_KEY, CODE_HL = "#1B2230", "#E6E8EE", "#98A1B3", "#8FD3CC", "#33405A"

FAMILY = {"sans": ("Inter", "Regular"), "semi": ("Inter", "SemiBold"), "bold": ("Inter Display", "Bold"),
          "mono": ("JetBrains Mono", "Regular"), "monob": ("JetBrains Mono", "Bold")}


@functools.lru_cache(None)
def font(kind, size):
    fam, style = FAMILY[kind]
    path = subprocess.run(["fc-match", "-f", "%{file}", f"{fam}:style={style}"],
                          capture_output=True, text=True, check=True).stdout
    # Basic layout keeps code free of ligatures.
    return ImageFont.truetype(path, size, layout_engine=ImageFont.Layout.BASIC)


@functools.lru_cache(None)
def rgb(h):
    return tuple(int(h[i:i + 2], 16) for i in (1, 3, 5))


def mix(fg, bg, a):
    return tuple(round(f * a + b * (1 - a)) for f, b in zip(rgb(fg), rgb(bg)))


def ease(x):
    x = min(1.0, max(0.0, x))
    return x * x * (3 - 2 * x)


KEYWORDS = re.compile(r"\b(def|theorem|let|if|then|else|match|with|by|example)\b")


class Scene:
    """One scene: a list of captions and a draw function. Time follows the captions."""

    def __init__(self, draw, *captions):
        self.draw, self.captions = draw, captions
        self.cues, t = [], 0.0
        for c in captions:
            d = round(max(2.8, len(c) / 17 + 0.7) * FPS) / FPS
            self.cues.append((t, t + d))
            t += d
        self.length = t


class Canvas:
    def __init__(self, scene, t):
        self.im = Image.new("RGB", (W, H), PAPER)
        self.d = ImageDraw.Draw(self.im)
        self.scene, self.t, self.boxes = scene, t, []

    def k(self, cue, delay=0.0, dur=0.45):
        """Eased 0..1 progress that starts `delay` seconds after caption `cue` begins."""
        return ease((self.t - self.scene.cues[cue][0] - delay) / dur)

    def text(self, x, y, s, size=24, kind="sans", color=INK, a=1.0, bg=PAPER, anchor="ls", slide=True):
        if a <= 0 or not s:
            return x
        f = font(kind, size)
        yy = y + (round((1 - a) * 8) if slide else 0)
        self.d.text((x, yy), s, font=f, fill=mix(color, bg, a), anchor=anchor)
        box = self.d.textbbox((x, yy), s, font=f, anchor=anchor)
        self.boxes.append((box, s))
        return box[2]

    def box(self, x0, y0, x1, y1, fill=CARD, a=1.0, bg=PAPER, r=8, outline=None, width=2):
        if a > 0:
            self.d.rounded_rectangle((x0, y0, x1, y1), r, fill=mix(fill, bg, a),
                                     outline=mix(outline, bg, a) if outline else None, width=width)

    def line(self, x0, y0, x1, y1, color=INK, a=1.0, width=3, bg=PAPER):
        """A line that grows from its first point as `a` goes from 0 to 1."""
        if a > 0:
            self.d.line((x0, y0, x0 + (x1 - x0) * a, y0 + (y1 - y0) * a), fill=rgb(color), width=width)

    def arrow(self, x0, y0, x1, y1, color=INK, a=1.0, width=3):
        self.line(x0, y0, x1, y1, color, a, width)
        if a >= 1:
            s = 9
            if y0 == y1:
                k = 1 if x1 > x0 else -1
                p = [(x1 + 2 * k, y1), (x1 - s * k, y1 - 7), (x1 - s * k, y1 + 7)]
            else:
                k = 1 if y1 > y0 else -1
                p = [(x1, y1 + 2 * k), (x1 - 7, y1 - s * k), (x1 + 7, y1 - s * k)]
            self.d.polygon(p, fill=rgb(color))

    def title(self, s, sub=None):
        self.text(60, 92, s, 38, "bold")
        if sub:
            self.text(60, 128, sub, 20, "sans", MUTED)

    def source(self, s):
        self.text(60, 604, s, 16, "sans", MUTED)

    def code(self, x, y, w, lines, first=None, size=19, a=1.0, hl=(), step=None, pad=16):
        """Code panel. `hl` holds highlighted line indexes; returns the panel's bottom edge."""
        step = step or round(size * 1.6)
        y1 = y + 2 * pad + step * len(lines) - 4
        self.box(x, y, x + w, y1, CODE_BG, a)
        for i, s in enumerate(lines):
            by = y + pad + step * i + size
            bg = CODE_BG
            if i in hl:
                bg = CODE_HL
                self.d.rectangle((x + 6, by - size - 3, x + w - 6, by + step - size - 3), fill=mix(bg, PAPER, a))
            cx = x + pad
            if first is not None:
                self.text(cx, by, f"{first + i:>3}", size, "mono", CODE_DIM, a, bg, slide=False)
                cx += round(font("mono", size).getlength("0" * 5))
            self._code_line(cx, by, s, size, a, bg)
        return y1

    def _code_line(self, x, y, s, size, a, bg):
        if not s.strip() or a <= 0:
            return
        f = font("mono", size)
        parts, pos = [], 0
        if s.lstrip().startswith(("--", "#")):
            parts = [(s, CODE_DIM)]
        else:
            for m in KEYWORDS.finditer(s):
                parts += [(s[pos:m.start()], CODE_FG), (m.group(), CODE_KEY)]
                pos = m.end()
            parts.append((s[pos:], CODE_FG))
        cx = x
        for p, col in parts:
            self.d.text((cx, y), p, font=f, fill=mix(col, bg, a), anchor="ls")
            cx += f.getlength(p)
        self.boxes.append((self.d.textbbox((x, y), s, font=f, anchor="ls"), s))

    def caption(self, s):
        self.d.rectangle((0, 624, W, H), fill=rgb(INK))
        lines = wrap(s, font("sans", 27), 1130)
        self.caption_lines = lines
        y = 684 if len(lines) == 1 else 664
        for i, l in enumerate(lines):
            self.d.text((W // 2, y + 36 * i), l, font=font("sans", 27), fill="white", anchor="ms")


def wrap(s, f, width):
    lines, cur = [], ""
    for w in s.split():
        nxt = (cur + " " + w).strip()
        if f.getlength(nxt) > width:
            lines.append(cur)
            nxt = w
        cur = nxt
    return lines + [cur]


def excerpt(name, dedent=0, pick=None):
    e = SRC["excerpts"][name]
    lines = [l[dedent:] for l in e["lines"]]
    a, b = pick or (0, len(lines))
    last = e["first"] + b - 1
    first = e["first"] + a
    span = f"line {first}" if first == last else f"lines {first}–{last}"
    return lines[a:b], first, f"{e['path']}, {span}, commit {SHA7}"


def frame(scene, t):
    c = Canvas(scene, t)
    scene.draw(c)
    i = next(i for i, (a, b) in enumerate(scene.cues) if t < b or i == len(scene.cues) - 1)
    c.caption(scene.captions[i])
    return c


def frames(scenes):
    for s in scenes:
        for i in range(round(s.length * FPS)):
            yield s, i / FPS


def stamp(t):
    ms = round(t * 1000)
    return f"{ms // 3600000:02}:{ms // 60000 % 60:02}:{ms // 1000 % 60:02}.{ms % 1000:03}"


def vtt(scenes):
    out, base, n = ["WEBVTT", ""], 0.0, 0
    for s in scenes:
        for (a, b), c in zip(s.cues, s.captions):
            n += 1
            out += [str(n), f"{stamp(base + a)} --> {stamp(base + b)}", c, ""]
        base += s.length
    return "\n".join(out)
