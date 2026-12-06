"""Join callgrind per-instruction counts for one function with its disassembly."""
import re, subprocess, sys
out, binary, fn, minc = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
counts = {}
cur = None
for line in open(out):
    line = line.rstrip("\n")
    if line.startswith("fn="):
        cur = line[3:]
    elif line.startswith(("cfn=", "cfi=", "cob=", "calls=", "fl=", "fi=", "fe=", "ob=")):
        continue
    elif cur and fn in cur:
        m = re.match(r"^(0x[0-9a-f]+) (?:\d+ )?(\d+)$", line)
        if m:
            counts[int(m.group(1), 16)] = counts.get(int(m.group(1), 16), 0) + int(m.group(2))
if len(sys.argv) > 5:
    base = int(sys.argv[5], 16)
    counts = {a - base: c for a, c in counts.items()}
print("addresses", len(counts), "sample", [hex(a) for a in list(counts)[:3]])
dis = subprocess.run(["objdump", "-d", "--no-show-raw-insn", binary], capture_output=True, text=True).stdout
total = 0
rows = []
for l in dis.splitlines():
    m = re.match(r"^\s*([0-9a-f]+):\s+(.*)$", l)
    if m:
        a = int(m.group(1), 16)
        if a in counts:
            total += counts[a]
            if counts[a] >= minc:
                rows.append((a, counts[a], m.group(2)))
print("total Ir in fn", total, "hot rows", len(rows))
for a, c, t in rows:
    print(f"{a:x} {c:8d} {t[:90]}")
