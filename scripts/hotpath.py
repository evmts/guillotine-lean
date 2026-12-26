"""Join prof.sh's absolute instruction counts for one function with objdump."""
import re
import subprocess
import sys


def instruction_counts(lines, function):
    counts = {}
    current = ""
    positions = events = []
    call = False
    for line in lines:
        line = line.strip()
        if line.startswith("positions:"):
            positions = line.split()[1:]
        elif line.startswith("events:"):
            events = line.split()[1:]
        elif line.startswith("fn="):
            current = line[3:]
        elif line.startswith("calls="):
            call = True
        elif line.startswith("0x"):
            if call:  # Inclusive callee cost, already counted at its own instructions.
                call = False
                continue
            if function not in current:
                continue
            if not positions or positions[0] != "instr" or "Ir" not in events:
                raise ValueError("expected instruction positions and Ir from prof.sh")
            fields = line.split()
            address = int(fields[0], 16)
            cost = int(fields[len(positions) + events.index("Ir")])
            counts[address] = counts.get(address, 0) + cost
    if not sum(counts.values()):
        raise ValueError(f"no instruction counts for {function!r}, use prof.sh")
    return counts


def main():
    out, binary, fn, minc = sys.argv[1:5]
    base = int(sys.argv[5], 16) if len(sys.argv) > 5 else 0
    with open(out) as stream:
        counts = {a - base: c for a, c in instruction_counts(stream, fn).items()}
    dis = subprocess.check_output(["objdump", "-d", "--no-show-raw-insn", binary], text=True)
    total = 0
    rows = []
    for line in dis.splitlines():
        match = re.match(r"^\s*([0-9a-f]+):\s+(.*)$", line)
        if match:
            address = int(match[1], 16)
            if address in counts:
                total += counts[address]
                if counts[address] >= int(minc):
                    rows.append((address, counts[address], match[2]))
    if total != sum(counts.values()):
        sys.exit("unmatched instruction counts, check binary and base address")
    print("total Ir in fn", total, "hot rows", len(rows))
    for a, c, text in rows:
        print(f"{a:x} {c:8d} {text[:90]}")


if __name__ == "__main__":
    main()
