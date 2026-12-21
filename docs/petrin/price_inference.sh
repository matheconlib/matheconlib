#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
: "${PETRIN_DATA:?Set PETRIN_DATA to the PyBLP data directory}"
mkdir -p .local results
export VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
rustc --edition 2021 -O -C target-cpu=native -C codegen-units=1 -Dwarnings src/derived.rs -o .local/derived
.local/derived "$PETRIN_DATA" results/rust2.csv results/pricing_inference.csv > results/derived.log
cat results/derived.log
