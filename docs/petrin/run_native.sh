#!/bin/bash
# Usage: PETRIN_DATA=/path/to/pyblp/data bash run_native.sh
set -euo pipefail
cd "$(dirname "$0")"
: "${PETRIN_DATA:?Set PETRIN_DATA to the directory of the three Petrin CSVs}"
mkdir -p .local results
export VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1
unset FULL_FORWARD AUDIT_POINT CHECK_DESIGN
flags=(--edition 2021 -C target-cpu=native -C codegen-units=1 -O -Dwarnings)
rustc "${flags[@]}" src/main.rs -o .local/fit
rustc "${flags[@]}" --test src/main.rs -o .local/tests
.local/tests --nocapture > results/tests.log 2>&1
PETRIN_FIT_TEST=1 .local/tests --nocapture >> results/tests.log 2>&1
.local/fit "$PETRIN_DATA" results/rust 1 > results/rust.log 2>&1
for i in 2 3; do
  .local/fit "$PETRIN_DATA" .local/rerun 1 > "results/rust_run$i.log" 2>&1
  for j in 0 1 2; do cmp "results/rust$j.csv" ".local/rerun$j.csv" >/dev/null || diff <(sed '/^stats,/d' "results/rust$j.csv") <(sed '/^stats,/d' ".local/rerun$j.csv"); done
done
for i in 1 2 3; do
  .local/fit "$PETRIN_DATA" .local/parallel 4 > "results/four_run$i.log" 2>&1
  for j in 0 1 2; do diff <(sed '/^stats,/d' "results/rust$j.csv") <(sed '/^stats,/d' ".local/parallel$j.csv"); done
done
FULL_FORWARD=1 .local/fit "$PETRIN_DATA" .local/forward 1 > results/forward.log 2>&1
cp .local/forward2.csv results/forward2.csv
grep 'solve_seconds=' results/{rust,rust_run*,four_run*,forward}.log
