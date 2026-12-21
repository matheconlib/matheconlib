#!/usr/bin/env bash
# Standalone optional supply checker: Apple Accelerate and Homebrew MPFR/GMP.
set -euo pipefail
[[ $# == 1 ]] || { echo 'usage: bash supply/build.sh BUILD_DIR' >&2; exit 64; }
mkdir -p "$1"
work=$(cd "$1" && pwd)
cd "$(dirname "$0")"
pfx=${BREW_PREFIX:-$(brew --prefix)}
cc -std=c11 -O2 -I"$pfx/opt/mpfr/include" -I"$pfx/opt/gmp/include" -c mpfr.c -o "$work/mpfr.o"
rustc --edition 2021 -O -C target-cpu=native -D warnings -A dead_code supply.rs -o "$work/supply" -C link-arg="$work/mpfr.o" -L "$pfx/opt/mpfr/lib" -L "$pfx/opt/gmp/lib" -l mpfr -l gmp
rustc --edition 2021 -O -C target-cpu=native -D warnings -A dead_code actions.rs -o "$work/actions"
