#!/usr/bin/env bash
# Alternate complete fits in separate fresh processes.
set -euo pipefail
cd "$(dirname "$0")/.."
: "${PETRIN_DATA:?Set PETRIN_DATA to the stock PyBLP data directory}"
PY=${PY:-python3}
repo=${UNIFIED6_REPO:-$PWD/.local/unified6}
repo=$(cd "$repo" && pwd)
[[ $(git -C "$repo" rev-parse HEAD) = bc502587a6c1b74143aa57128aedabafc6f31fe2 ]]
git -C "$repo" diff --quiet HEAD -- pyblp benchmarks
export VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONHASHSEED=0
unset AUDIT_POINT CHECK_DESIGN FULL_FORWARD PSEUDO_INVERSES PYBLP_PATH
hashes="$PWD/reference/inputs.sha256"
for path in "$PETRIN_DATA" "$repo/pyblp/data"; do
    (cd "$path" && shasum -a 256 -c "$hashes")
done
mkdir -p .local results
run=$(mktemp -d "$PWD/.local/pairs.XXXXXX")
echo "Trial directory $run"
rustc --edition 2021 -O -C target-cpu=native -C codegen-units=1 -Dwarnings src/main.rs -o "$run/fit"
run_rust() {
    "$run/fit" "$PETRIN_DATA" "$run/rust$1-" 6 > "$run/rust$1.log" 2>&1
    grep solve_seconds "$run/rust$1.log"
}
run_unified() {
    PYBLP_PATH="$repo" "$PY" "$repo/benchmarks/petrin_fit.py" "$run/unified$1.npz" --processes 6 --adjoint \
        > "$run/unified$1.log" 2>&1 || { cat "$run/unified$1.log"; return 1; }
    tail -3 "$run/unified$1.log"
}
for i in 1 2 3 4 5; do
    echo "Pair $i"
    if (( i % 2 )); then
        run_unified "$i"
        run_rust "$i"
    else
        run_rust "$i"
        run_unified "$i"
    fi
done
"$PY" reference/paired.py "$run"
