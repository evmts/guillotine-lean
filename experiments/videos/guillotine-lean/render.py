"""Render the videos. python3 render.py [state|product|engineering ...] [--out DIR] [--stills DIR]"""
import argparse, importlib, pathlib, subprocess
from PIL import Image
from kit import FPS, H, HERE, W, frame, frames, vtt

NAMES = ("state", "product", "engineering")


def render(name, out):
    scenes = importlib.import_module(name).SCENES
    (HERE / "captions" / f"{name}.vtt").write_text(vtt(scenes), encoding="utf-8")
    cmd = ["ffmpeg", "-y", "-loglevel", "error", "-f", "rawvideo", "-pix_fmt", "rgb24", "-s", f"{W}x{H}",
           "-r", str(FPS), "-i", "-", "-an", "-c:v", "libx264", "-preset", "medium", "-crf", "18",
           "-threads", "1", "-x264-params", "threads=1", "-pix_fmt", "yuv420p", "-movflags", "+faststart",
           str(out / f"{name}.mp4")]
    p = subprocess.Popen(cmd, stdin=subprocess.PIPE)
    n = 0
    for scene, t in frames(scenes):
        p.stdin.write(frame(scene, t).im.tobytes())
        n += 1
    p.stdin.close()
    if p.wait():
        raise SystemExit("ffmpeg failed")
    print(f"{name}: {n} frames, {n / FPS:.2f} s")


def stills(name, out):
    """Contact sheets: the end of every caption, two per row."""
    scenes = importlib.import_module(name).SCENES
    ims = [frame(s, b - 1 / FPS).im for s in scenes for _, b in s.cues]
    for k in range(0, len(ims), 6):
        sheet = Image.new("RGB", (2 * 960, 3 * 540))
        for i, im in enumerate(ims[k:k + 6]):
            sheet.paste(im.resize((960, 540), Image.Resampling.LANCZOS), (i % 2 * 960, i // 2 * 540))
        sheet.save(out / f"{name}-{k // 6}.png")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("names", nargs="*", default=NAMES)
    ap.add_argument("--out", type=pathlib.Path, default=pathlib.Path("out"))
    ap.add_argument("--stills", action="store_true", help="write contact sheets instead of video")
    args = ap.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    for name in args.names:
        (stills if args.stills else render)(name, args.out)
