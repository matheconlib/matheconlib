#!/usr/bin/env bash
# Compile a native fit. The upstream optimizer is standalone C, without a Python runtime.
set -euo pipefail
[[ $# == 1 ]] || { echo "Usage: bash build.sh BUILD_DIR" >&2; exit 64; }
mkdir -p "$1"
work=$(cd "$1" && pwd)
cd "$(dirname "$0")"
[[ $(uname -s) == Darwin ]] || { echo "This benchmark uses Apple Accelerate." >&2; exit 1; }
src="$work/lbfgsb.c"
if ! test -s "$src"; then
  curl --fail --silent --show-error --location --proto '=https' \
   https://raw.githubusercontent.com/scipy/scipy/v1.17.1/scipy/optimize/__lbfgsb.c -o "$src"
fi
(cd "$work"; echo '0519789db86a2f80398b6c8e14d081fcd95b6136574388b36751042ea8861f5d  lbfgsb.c' | shasum -a 256 -c)
# The optimizer only needs the standalone BLAS/LAPACK declarations.
printf '#include <math.h>\n#include <Accelerate/Accelerate.h>\n' > "$work/__lbfgsb.h"
clang -O3 -Wno-deprecated-declarations -c "$src" -o "$work/optimizer.o"
rustc --edition 2021 -C opt-level=3 -C target-cpu=native -C codegen-units=1 \
    -C link-arg="$work/optimizer.o" -D warnings src/fit.rs -o "$work/fit"
