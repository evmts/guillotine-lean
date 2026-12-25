# guillotine-lean videos

Three silent, captioned 1280x720 videos at 24 fps, drawn with Python and Pillow and encoded with ffmpeg.

| Video | Length | Subject |
| --- | ---: | --- |
| `state` | 65.71 s | Test results, speed, purpose, neighbours, and which adoption figures are unavailable |
| `product` | 69.25 s | A recorded run of the proof hygiene script, including a fake proof it must reject |
| `engineering` | 87.29 s | The five-byte test at `Tests.lean:31-34`, traced with 12 gas and with 11 gas |

All project facts refer to `evmts/guillotine-lean` commit `56a3ccfb99c56d65944f48622b4a1fc5d8b76321`.

## Render

Needs Python 3.10+, Pillow, ffmpeg with libx264, fontconfig (`fc-match`), and the Inter and JetBrains Mono fonts.
Made with Python 3.13.18, Pillow 13.0.0 and ffmpeg 6.1.1. Another font will change the layout, so run the checks after a font change.

```sh
python3 render.py --out OUT            # all three; or name one: python3 render.py state --out OUT
python3 render.py --stills --out OUT   # contact sheets of every caption
python3 check.py --videos OUT --src SOURCE_TREE
```

Rendering uses one encoder thread. It also rewrites `captions/*.vtt` from the scene files, which hold the only copy of the caption text.

## Refresh the data

```sh
python3 extract.py SOURCE_TREE               # data/source.json: figures and code excerpts
python3 capture_product.py SOURCE_TREE NEW_DIR   # data/transcript.json: runs the project's script on a copy
```

`data/registry.json` was copied by hand from the crates.io API responses listed in `CITATIONS.md`.

## Files

- `state.py`, `product.py`, `engineering.py`: scenes and captions
- `kit.py`: drawing, timing and WebVTT
- `model.py`: Python model of the jump path, used for the gas values in `engineering`
- `check.py`: caption, layout, data and video checks

## Limits

- No Lean code was built or run. `AGENTS.md` allows builds only in the project's Cloudflare containers, which need its own access.
- `product` therefore covers stage 1 of `scripts/check_proofs.sh` only. The video says so.
- The gas values in `engineering` come from `model.py`. They agree with the results `Tests.lean` expects, but they are not output from the Lean binary.
- Stars, forks, contributors, history, users and downloads of guillotine-lean are shown as unavailable.
