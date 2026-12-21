#!/usr/bin/env bash
set -euo pipefail
[[ $# == 3 ]] || { echo 'usage: actions.sh ORIGINAL_DATA REPORT_DIR BUILD_DIR' >&2; exit 64; }
data=$(cd "$1" && pwd)
out=$(cd "$2" && pwd)
work=$(cd "$3" && pwd)
export VECLIB_MAXIMUM_THREADS=1
bash "$(dirname "$0")/build.sh" "$work"
"$work/actions" "$data" "$work/nodes4096" "$out" | tee "$out/cross/actions.txt"
