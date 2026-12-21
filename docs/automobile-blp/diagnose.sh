#!/usr/bin/env bash
# Separate the post-fit profit exercise from the time to solve.
set -euo pipefail
[[ $# == 3 ]] || { echo "Usage: bash diagnose.sh ORIGINAL_DATA REPORT_DIR BUILD_DIR" >&2; exit 64; }
export VECLIB_MAXIMUM_THREADS=1 SUPPLY_THREADS=7
data=$(cd "$1" && pwd)
out=$(cd "$2" && pwd)
work=$(cd "$3" && pwd)
cd "$(dirname "$0")"
bash supply/build.sh "$work"
mkdir -p "$out/supply"
"$work/supply" "$data" "$out/verified" "$out/supply" | tee "$out/supply/supply.txt"
mkdir -p "$work/pybase" "$out/supply-pyblp"
# Reuse the supplied binary64 reference after its archived hash check.
(cd reference && shasum -a 256 -c checksums.txt)
ref=${REFERENCE_DIR:-"$PWD/reference"}
unzip -qo "$ref/step2.npz" -d "$work/pybase"
for k in delta theta costs; do
    src="$work/pybase/$k.npy"
    # This pinned NPZ uses a 128-byte NPY prefix and contiguous little-endian doubles.
    head -c 128 "$src" | grep -aq "'descr': '<f8', 'fortran_order': False"
    tail -c +129 "$src" > "$work/pybase/$k.bin"
done
"$work/supply" "$data" "$work/pybase" "$out/supply-pyblp" | tee "$out/supply-pyblp/supply.txt"
bash compare-supply.sh "$out/supply" "$out/supply-pyblp" | tee "$out/supply-comparison.csv"
