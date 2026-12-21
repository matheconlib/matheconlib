#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
: "${PETRIN_DATA:?Set PETRIN_DATA to the PyBLP data directory}"
PY=${PY:-python3}
export VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONHASHSEED=0
source reference/forward_driver.sh
unset PYBLP_PATH PSEUDO_INVERSES
"$PY" reference/point.py
"$PY" reference/common.py stock > results/common_stock.log 2>&1
PYBLP_PATH="$repo" "$PY" reference/common.py unified > results/common_unified.log 2>&1
AUDIT_POINT=.local/point.txt CHECK_DESIGN=reference/design.txt .local/fit "$PETRIN_DATA" results/common_rust 4 > results/audit.log 2>&1
"$PY" reference/report.py > results/comparison.txt
tail -6 results/comparison.txt
