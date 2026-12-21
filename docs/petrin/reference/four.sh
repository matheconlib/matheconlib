#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
PY=${PY:-python3}
export VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONHASHSEED=0
source reference/forward_driver.sh
unset PYBLP_PATH PSEUDO_INVERSES
PYBLP_PATH="$repo" "$PY" reference/petrin_upstream.py estimate 4 results/four_unified.npz > results/four_unified.log 2>&1
"$PY" reference/petrin_upstream.py estimate 4 results/four_stock.npz > results/four_stock.log 2>&1
grep 'estimate in ' results/four_{unified,stock}.log
