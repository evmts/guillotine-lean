"""Find the first opcode at which two EVM engines disagree.

    divergence.py --left BIN --right BIN --workload FILE [--method digest|stream]

stream  Works with any engine that has the canonical `--trace -` flag. Compares the
        two NDJSON streams in lockstep, in constant memory, and stops at the first
        difference.
digest  Needs engines with `--digest N` and `--from/--to` (see engine.c). Compares
        one hash per N steps, then re-executes only the first differing window as
        NDJSON. It also catches stores whose memory contents are wrong before any
        later load exposes them, and gas errors in a caller before its callee returns. It cannot see an engine that charges the right
        gas but reports a wrong `gasCost`; use stream for that.

Prints one JSON report. Exit status: 0 agree, 1 diverge, 2 the comparison failed.
"""

import argparse
from collections import deque
import json
import subprocess
import sys

STATE = ("pc", "op", "gas", "depth", "memSize", "refund", "stack")
OUTCOME = ("success", "gas_used", "output_hex", "steps")
STATIC = {"MLOAD": 3, "MSTORE": 3, "MSTORE8": 3}
CONTEXT = 6


class Engine:
    def __init__(self, binary, name, workload, flags):
        self.name = name
        self.run = subprocess.Popen([binary, "--workload", workload, "--engine", name, *flags],
                                    stdout=subprocess.PIPE, bufsize=1 << 20)

    def finish(self):
        self.run.stdout.close()
        if self.run.wait():
            raise RuntimeError(f"{self.name} exited {self.run.returncode}")

    def stop(self):
        if self.run.poll() is None:
            self.run.kill()
        self.run.stdout.close()
        self.run.wait()


def stack_diff(a, b):
    """Differing stack slots, counted from the bottom, without printing the rest."""
    out = {}
    for i in range(max(len(a), len(b))):
        pair = [s[i] if i < len(s) else None for s in (a, b)]
        if pair[0] != pair[1]:
            out[str(i)] = pair
            if len(out) == 8:
                break
    return out


def differences(a, b):
    diff = {k: [a.get(k), b.get(k)] for k in STATE if a.get(k) != b.get(k)}
    if "stack" in diff:
        diff["stack"] = stack_diff(a["stack"], b["stack"])
    return diff


def convention(a, b, next_a, next_b):
    """One side reports static cost and the other the total the next gas reading confirms."""
    if not next_a or not next_b or "summary" in next_a or "summary" in next_b:
        return False
    if not a["depth"] == b["depth"] == next_a["depth"] == next_b["depth"]:
        return False
    charged = a["gas"] - next_a["gas"]
    return (a["opName"] in STATIC and charged == b["gas"] - next_b["gas"] and
            sorted((a["gasCost"], b["gasCost"])) == sorted((STATIC[a["opName"]], charged)))


def brief(row):
    return {k: row[k] for k in ("step", "depth", "pc", "opName", "gas")} | {"top": row["stack"][-3:][::-1]}


def walk(left, right, fast=True):
    """Compare two NDJSON row streams. Returns (verdict, rows seen)."""
    history, pending, seen, conventions = deque(maxlen=CONTEXT), None, 0, 0

    def found(kind, step, culprit, diff):
        return {"agree": False, "kind": kind, "visible_at_step": step,
                "culprit": culprit and brief(culprit), "left_right": diff, "before": list(history)}, seen

    previous = None
    while True:
        la, lb = left.readline(), right.readline()
        if not la and not lb:
            break
        a = json.loads(la) if la else None
        b = a if fast and la == lb else json.loads(lb) if lb else None
        if pending:                                  # needs the following gas reading
            if not convention(*pending, a, b):
                return found("reported gasCost", pending[0]["step"], pending[0],
                             {"gasCost": [pending[0]["gasCost"], pending[1]["gasCost"]]})
            conventions, pending = conventions + 1, None
        if (a is None) != (b is None):
            raise RuntimeError("one trace ended without a summary")
        ended = [r is None or "summary" in r for r in (a, b)]
        if all(ended):
            if a and b and a is not b:
                diff = {k: [a.get(k), b.get(k)] for k in OUTCOME if a.get(k) != b.get(k)}
                if diff:
                    return found("transaction outcome", None, previous, diff)
            break
        if any(ended):
            return found("one engine stopped", (b if ended[0] else a)["step"], previous, {"stopped": ended})
        if a is not b:
            diff = differences(a, b)
            if diff:
                return found("state", a["step"], previous, diff)
            if a.get("h") != b.get("h"):
                return found("untraced state (memory contents or caller gas)", a["step"], previous, {})
            if a["gasCost"] != b["gasCost"]:
                pending = (a, b)
        if previous:
            history.append(brief(previous))
        previous, seen = a, seen + 1
    if pending:
        return found("reported gasCost", pending[0]["step"], pending[0],
                     {"gasCost": [pending[0]["gasCost"], pending[1]["gasCost"]]})
    return {"agree": True, "static_cost_reports": conventions}, seen


def stream(args, flags=(), fast=True):
    pair = [Engine(*spec, args.workload, ["--trace", "-", *flags]) for spec in args.engines]
    try:
        verdict, seen = walk(*(e.run.stdout for e in pair), fast)
        if verdict["agree"]:
            for e in pair:
                e.finish()
        return verdict | {"rows_compared": seen}
    finally:
        for e in pair:
            e.stop()


def digest(args):
    pair = [Engine(*spec, args.workload, ["--digest", str(args.window)]) for spec in args.engines]
    good = windows = received = 0
    try:
        while True:
            la, lb = (e.run.stdout.readline() for e in pair)
            received += len(la) + len(lb)
            if not la or not lb:
                raise RuntimeError("digest stream ended without a summary")
            ends = la.startswith(b"{"), lb.startswith(b"{")
            if all(ends):
                a, b = json.loads(la), json.loads(lb)
                if all(a[k] == b[k] for k in OUTCOME):
                    for e in pair:
                        e.finish()
                    return {"agree": True, "steps": a["steps"], "windows": windows, "digest_bytes": received}
                break
            if la != lb:
                break
            good, windows = int(la.split()[0]), windows + 1
    finally:
        for e in pair:
            e.stop()
    # Everything up to `good` agrees. Overlap a few steps for context and blame.
    lo, hi = max(0, good - CONTEXT - 1), good + args.window + 1
    verdict = stream(args, ["--from", str(lo), "--to", str(hi)])
    if verdict["agree"]:
        raise RuntimeError(f"digests differ after step {good} but the re-executed window agrees: "
                           "an engine is not deterministic or its digest is wrong")
    return verdict | {"windows": windows + 1, "digest_bytes": received}


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--left", required=True)
    p.add_argument("--right", required=True)
    p.add_argument("--left-engine", default="guillotine-cpp")
    p.add_argument("--right-engine", default="guillotine-lean")
    p.add_argument("--workload", required=True)
    p.add_argument("--method", choices=["digest", "stream", "stream-parse-all"], default="digest")
    p.add_argument("--window", type=int, default=4096)
    args = p.parse_args()
    args.engines = [(args.left, args.left_engine), (args.right, args.right_engine)]
    try:
        report = digest(args) if args.method == "digest" else stream(args, fast=args.method == "stream")
    except (RuntimeError, ValueError, OSError, TypeError, KeyError, IndexError, AttributeError, subprocess.SubprocessError) as error:
        print(json.dumps({"error": str(error)}))
        return 2
    print(json.dumps(report, indent=1))
    return 0 if report["agree"] else 1


if __name__ == "__main__":
    sys.exit(main())
