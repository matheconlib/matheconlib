#!/usr/bin/env bash
# Standalone post-fit diagnostic. Inputs are raw little-endian f64 arrays.
set -euo pipefail
[[ $# == 3 ]] || { echo 'usage: check-supply.sh DATA FIT_OUTPUT REPORT_OUTPUT' >&2; exit 64; }
data=$(cd "$1" && pwd)
fit=$(cd "$2" && pwd)
mkdir -p "$3"
out=$(cd "$3" && pwd)
source_dir=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/blp-supply.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
export VECLIB_MAXIMUM_THREADS=1
bash "$source_dir/build.sh" "$work"
if [[ -n ${SUPPLY_BINARY:-} ]]; then
  mkdir -p "$(dirname "$SUPPLY_BINARY")"
  cp "$work/supply" "$SUPPLY_BINARY"
fi
{
  (cd "$data" && shasum -a 256 blp_agents.csv blp_products.csv)
  (cd "$fit" && shasum -a 256 theta.bin delta.bin costs.bin)
} > "$out/supply-inputs.sha256"
"$work/supply" "$data" "$fit" "$out" | tee "$out/supply.txt"
