#!/bin/bash
# Inside the container: collect absolute instruction positions for hotpath.py.
set -euo pipefail
workload=${1:?workload required}
mode=${2:?mode required}
samples=${3:-10}
limit=${4:-34}
[[ "$limit" =~ ^[1-9][0-9]*$ ]] || { echo "invalid row count" >&2; exit 2; }
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
valgrind --tool=callgrind --dump-instr=yes --compress-pos=no --compress-strings=no \
  --callgrind-out-file="$tmp/profile" .lake/build/bin/guillotine-lean-bench \
  --workload "/tmp/workloads/$workload.json" --mode "$mode" --warmup 0 \
  --min-samples "$samples" --max-samples "$samples" --target-ms 0 >/dev/null
if ! awk '
  /^positions: instr/ { pos = NF }
  /^events: Ir/ { ir = 1 }
  /^0x[[:xdigit:]]+ / && pos && ir && $pos + 0 > 0 { found = 1 }
  END { exit !found }
' "$tmp/profile"; then
  echo "No instruction counts in Callgrind output" >&2
  exit 1
fi
callgrind_annotate --inclusive=yes "$tmp/profile" >"$tmp/annotation"
grep -E 'lp_guillotine|lean_[a-z_]* \[|mi_|mem[a-z]*_|lean::' "$tmp/annotation" |
  grep -Ev "initialize|Parser|Lean_|Bench_main|Bench_prepare|Json|_main|lean_mark|lean_st_ref|lean_io_|obj_once" |
  sed 's/ \[.*//; s/???://; s/lp_guillotine_//; s/__private_//' >"$tmp/rows" || {
    echo "No matching Callgrind annotation rows" >&2
    exit 1
  }
dest="/tmp/cg.$workload.$mode"
mv "$tmp/profile" "$dest"
echo "== $workload $mode ($samples samples): inclusive Ir ($dest)"
head -n "$limit" "$tmp/rows" | cut -c1-150
