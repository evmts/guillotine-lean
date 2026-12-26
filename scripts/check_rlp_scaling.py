"""Optional container check using Callgrind instruction counts, independent of host timing."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def instructions(n):
    with TemporaryDirectory() as directory:
        out = Path(directory, "rlp.cg")
        size = subprocess.check_output([
            "valgrind", "--tool=callgrind", f"--callgrind-out-file={out}",
            ".lake/build/bin/guillotine-lean-test", "--rlp-keys", str(n)], text=True)
        if int(size) != 33 * n:
            raise ValueError(f"wrong encoded length for {n} keys")
        for line in out.read_text().splitlines():
            if line.startswith("totals:"):
                return int(line.split()[1])
        raise ValueError("missing Callgrind totals")


if __name__ == "__main__":
    startup = instructions(0)
    small = instructions(1024) - startup
    large = instructions(4096) - startup
    # Four times the keys should take roughly 4x the work. Recopying every
    # suffix approaches 16x. Allow room for growth and allocator boundaries.
    if not 0 < small < large < 8 * small:
        raise SystemExit(f"unexpected RLP scaling: {small} -> {large} instructions")
    print(f"RLP 1024 -> 4096 keys: {large / small:.2f}x instructions")
