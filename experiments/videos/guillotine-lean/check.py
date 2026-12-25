"""Checks. python3 check.py [--videos DIR] [--src SRC_DIR]

Always: caption timing and wording limits, text inside the safe area, no overlapping
text, model results against the expectations in Tests.lean. With --videos: stream and
frame checks on the MP4s. With --src: excerpts and figures against the source tree.
"""
import argparse, importlib, json, pathlib, re, subprocess
from PIL import Image, ImageChops, ImageStat
import kit
from kit import FPS, H, HERE, W, frame, vtt
from model import CODE, jump_trace, run_plain
from render import NAMES

ok = True


def check(name, passed, detail=""):
    global ok
    ok &= bool(passed)
    print("PASS" if passed else "FAIL", name, detail)


def layout(name, scenes):
    out, hits, n = set(), set(), 0
    for si, s in enumerate(scenes):
        for i in range(0, round(s.length * FPS), 6):
            c, n = frame(s, i / FPS), n + 1
            for (x0, y0, x1, y1), t in c.boxes:
                if x0 < 40 or y0 < 24 or x1 > W - 40 or y1 > 618:
                    out.add((si, t))
            for j, (a, ta) in enumerate(c.boxes):
                for b, tb in c.boxes[:j]:
                    if min(a[2], b[2]) - max(a[0], b[0]) > 1 and min(a[3], b[3]) - max(a[1], b[1]) > 1:
                        hits.add((si, ta, tb))
            if len(c.caption_lines) > 2:
                out.add((si, c.caption_lines[0]))
    check(f"{name}: text inside safe area", not out, f"{n} frames sampled {sorted(out) or ''}")
    check(f"{name}: no overlapping text", not hits, sorted(hits) or "")


def captions(name, scenes):
    total = sum(s.length for s in scenes)
    check(f"{name}: 45-90 s", 45 <= total <= 90, f"{total:.2f} s")
    text = (HERE / "captions" / f"{name}.vtt").read_text(encoding="utf-8")
    check(f"{name}: sidecar matches scenes", text == vtt(scenes))
    sec = lambda m: int(m[0]) * 3600 + int(m[1]) * 60 + float(m[2])
    spans = [(sec(m[:3]), sec(m[3:])) for m in re.findall(r"(\d+):(\d+):([\d.]+) --> (\d+):(\d+):([\d.]+)", text)]
    gaps = max(abs(a[1] - b[0]) for a, b in zip(spans, spans[1:]))
    check(f"{name}: captions cover the whole video", spans[0][0] == 0 and gaps < 0.002 and abs(spans[-1][1] - total) < 0.002)
    rate = max(len(c) / (b - a) for s in scenes for (a, b), c in zip(s.cues, s.captions))
    check(f"{name}: reading speed at most 17 characters/s", rate <= 17, f"{rate:.1f}")


def video(name, scenes, path):
    p = json.loads(subprocess.run(["ffprobe", "-v", "error", "-count_frames", "-show_streams", "-show_format", "-of", "json", path],
                                  capture_output=True, text=True, check=True).stdout)
    v, want = p["streams"][0], sum(round(s.length * FPS) for s in scenes)
    check(f"{name}.mp4: one video stream, no audio", len(p["streams"]) == 1 and v["codec_type"] == "video")
    check(f"{name}.mp4: 1280x720, 24 fps, yuv420p", (v["width"], v["height"], v["r_frame_rate"], v["pix_fmt"]) == (W, H, "24/1", "yuv420p"))
    check(f"{name}.mp4: frames and duration", int(v["nb_read_frames"]) == want and abs(float(p["format"]["duration"]) - want / FPS) < 0.05,
          f"{want} frames, {want / FPS:.2f} s")
    base, worst = 0, 0
    for s in scenes:  # decoded frame near the end of each scene against a fresh drawing
        i = round(s.length * FPS) - 3
        raw = subprocess.run(["ffmpeg", "-v", "error", "-threads", "1", "-ss", f"{(base + i) / FPS:.4f}", "-i", path, "-frames:v", "1",
                              "-f", "rawvideo", "-pix_fmt", "rgb24", "-"], capture_output=True, check=True).stdout
        diff = ImageStat.Stat(ImageChops.difference(Image.frombytes("RGB", (W, H), raw), frame(s, i / FPS).im)).mean
        worst = max(worst, *diff)
        base += round(s.length * FPS)
    check(f"{name}.mp4: decoded frames match drawings", worst < 4, f"largest mean channel difference {worst:.2f} of 255")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--videos", type=pathlib.Path)
    ap.add_argument("--src", type=pathlib.Path)
    args = ap.parse_args()
    for tier in ("adaptive", "tier1"):
        got = [jump_trace(CODE, g, tier)[:2] for g in (12, 11)]
        check(f"model: {tier} agrees with Tests.lean:31-34", got == [(True, 0), (False, 0)], got)
    check("model: Tests.lean:61 loop takes no jump", run_plain(bytes.fromhex("5f5b6001018060081060025760005260206000f3"))[1] == [])
    tr = {r["label"]: r["exit"] for r in json.loads((HERE / "data/transcript.json").read_text(encoding="utf-8"))["runs"]}
    check("transcript: only the fake proof failed", tr == {"clean": 0, "honest": 0, "fake": 1, "repaired": 0, "unit": 0}, tr)
    if args.src:
        from extract import extract
        check("data/source.json matches the source tree",
              json.loads(json.dumps(extract(args.src))) == kit.SRC)
    for name in NAMES:
        scenes = importlib.import_module(name).SCENES
        captions(name, scenes)
        layout(name, scenes)
        if args.videos:
            video(name, scenes, str(args.videos / f"{name}.mp4"))
    raise SystemExit(0 if ok else 1)
