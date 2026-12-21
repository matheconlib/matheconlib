#!/bin/bash
# No estimation code here. Each process calls the upstream benchmark's solve.
set -euo pipefail
cd "$(dirname "$0")/.."
PY=${PY:-python3}
mkdir -p .local results
export VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONHASHSEED=0
unset PYBLP_PATH PSEUDO_INVERSES
source reference/forward_driver.sh
if [[ ${1:-full} == full ]]; then
  "$PY" reference/benchmark.py design
  "$PY" reference/benchmark.py stock > results/stock.log 2>&1
  PYBLP_PATH="$repo" "$PY" reference/benchmark.py unified > results/unified.log 2>&1
fi
for trial in 2 3; do
  PYBLP_PATH="$repo" "$PY" reference/benchmark.py "rep$trial" > "results/unified_run$trial.log" 2>&1
  mv results/rep"$trial"[01].npz .local/
done
grep 'SOLVE_ONLY_SECONDS' results/{stock,unified,unified_run?}.log
