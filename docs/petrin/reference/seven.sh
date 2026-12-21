#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
: "${PY:?Set PY to Python with NumPy}"
: "${PETRIN_DATA:?Set PETRIN_DATA to the Petrin CSV directory}"
: "${UNIFIED6_REPO:?Set UNIFIED6_REPO to pinned Unified.6 checkout}"
export VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1
mkdir -p .local results
"$PY" reference/seven.py prepare
rustc --edition 2021 -C target-cpu=native -C codegen-units=1 -O src/seven.rs -o .local/seven
.local/seven "$PETRIN_DATA" .local/seven.txt .local/seven-raw.csv
"$PY" reference/seven.py compare
"$PY" reference/profile_check.py
