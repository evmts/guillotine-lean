#!/bin/bash
# Inside the container: callgrind summary for one workload and mode.
B=.lake/build/bin/guillotine-lean-bench
N=${3:-10}
valgrind --tool=callgrind --callgrind-out-file=/tmp/cg.$1.$2 $B --workload /tmp/workloads/$1.json --mode $2 --warmup 0 --min-samples $N --max-samples $N --target-ms 0 > /dev/null 2>/dev/null
echo "== $1 $2 ($N samples): inclusive Ir under the timed call, guillotine and runtime functions"
callgrind_annotate --inclusive=yes /tmp/cg.$1.$2 2>/dev/null | grep "lp_guillotine\|lean_[a-z_]* \[\|mi_\|mem[a-z]*_\|lean::" | grep -v "initialize\|Parser\|Lean_\|Bench_main\|Bench_prepare\|Json\|_main\|lean_mark\|lean_st_ref\|lean_io_\|obj_once" | sed 's/ \[.*//; s/???://; s/lp_guillotine_//; s/__private_//' | head -${4:-34} | cut -c1-150
