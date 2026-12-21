#!/bin/bash
# PETRIN_DATA=/path/to/pyblp/data [N_PAIRS=7] [WORKERS=7] bash reference/workers.sh
# Times are the executable's solve_seconds (including worker shutdown), not process wall time.
set -euo pipefail
cd "$(dirname "$0")/.."
: "${PETRIN_DATA:?Set PETRIN_DATA to the three Petrin CSVs}"
N_PAIRS=${N_PAIRS:-7}
WORKERS=${WORKERS:-7}
for value in "$N_PAIRS" "$WORKERS"; do
    [[ $value =~ ^[1-9][0-9]*$ ]] || { echo 'N_PAIRS and WORKERS must be positive integers' >&2; exit 2; }
done
export LC_ALL=C
export VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1
unset FULL_FORWARD AUDIT_POINT CHECK_DESIGN
hashes="$PWD/reference/inputs.sha256"
(cd "$PETRIN_DATA" && shasum -a 256 -c "$hashes")
mkdir -p .local results
temp=$(mktemp -d "$PWD/.local/workers.XXXXXX")
mkdir "$temp/before"
echo "Retained baseline sources, both binaries and final fit prefixes: $temp"
git -C ../.. archive 3debf748983c124ca3d96f4dc796520d3fe2db9c docs/petrin/src |
    tar -xf - -C "$temp/before" --strip-components 3
flags=(--edition 2021 -C target-cpu=native -C codegen-units=1 -O -Dwarnings)
rustc "${flags[@]}" "$temp/before/main.rs" -o "$temp/baseline"
rustc "${flags[@]}" src/main.rs -o "$temp/candidate"

seconds() {
    awk '/solve_seconds=/ {
        for (i=1; i<=NF; i++) if ($i ~ /^solve_seconds=/) {
            split($i,a,"=");
            if (a[2] !~ /^[0-9]+[.][0-9]+$/ || a[2]+0 <= 0) exit 1;
            printf "%.9f\n",a[2]; found++;
        }
    } END {if (found != 1) exit 1}' "$1"
}
# Only stats elapsed time is removed; counts and every other field remain exact.
verify() {
    local prefix=$1 j suffix
    passed=0
    for j in 0 1 2; do
        if [[ -f ${prefix}${j}.csv ]] && cmp -s \
            <(sed -E 's/^stats,[^,]+,/stats,/' "$temp/serial${j}.csv") \
            <(sed -E 's/^stats,[^,]+,/stats,/' "${prefix}${j}.csv"); then
            passed=$((passed + 1))
        else
            echo "Mismatch: ${prefix}${j}.csv" >&2
        fi
    done
    for suffix in _price.f64 _products.csv; do
        if cmp -s "$temp/serial${suffix}" "${prefix}${suffix}"; then
            passed=$((passed + 1))
        else
            echo "Mismatch: ${prefix}${suffix}" >&2
        fi
    done
}
run_fit() {
    local name=$1
    rm -f "$temp/$name"{0.csv,1.csv,2.csv,_price.f64,_products.csv}
    "$temp/$name" "$PETRIN_DATA" "$temp/$name" "$WORKERS" > "$temp/$name.log" 2>&1 || {
        cat "$temp/$name.log" >&2; return 1;
    }
    elapsed=$(seconds "$temp/$name.log")
    verify "$temp/$name"
}
# Fresh serial candidate fit, excluded from paired timings and kept for every comparison.
"$temp/candidate" "$PETRIN_DATA" "$temp/serial" 1 > "$temp/serial.log" 2>&1 || {
    cat "$temp/serial.log" >&2; exit 1;
}
echo "Serial reference: $(seconds "$temp/serial.log") seconds, workers=1"
for suffix in 0.csv 1.csv 2.csv _price.f64 _products.csv; do
    [[ -s $temp/serial$suffix ]] || { echo "Missing serial output: $suffix" >&2; exit 1; }
done
csv=${WORKER_TIMINGS:-results/workers.csv}
printf '%s\n' 'pair,order,workers,baseline_seconds,candidate_seconds,baseline_over_candidate,baseline_checks_passed,candidate_checks_passed,checks_per_fit,baseline_under_3,candidate_under_3' > "$csv"
for ((pair=1; pair<=N_PAIRS; pair++)); do
    if (( pair % 2 )); then
        order=baseline-first
        run_fit baseline; before=$elapsed; before_pass=$passed
        run_fit candidate; after=$elapsed; after_pass=$passed
    else
        order=candidate-first
        run_fit candidate; after=$elapsed; after_pass=$passed
        run_fit baseline; before=$elapsed; before_pass=$passed
    fi
    # Record every completed pair before enforcing correctness; speed is never an exit gate.
    awk -v p="$pair" -v o="$order" -v w="$WORKERS" -v b="$before" -v a="$after" \
        -v bp="$before_pass" -v ap="$after_pass" 'BEGIN {
        printf "%d,%s,%d,%.9f,%.9f,%.9f,%d,%d,5,%d,%d\n",p,o,w,b,a,b/a,bp,ap,(b<3),(a<3)
    }' | tee -a "$csv"
    if (( before_pass != 5 || after_pass != 5 )); then
        echo "Exact-output verification failed; timings retained in $csv and fits in $temp" >&2
        exit 1
    fi
done
awk -F, '
function median(v,n, i,j,t) {
    for(i=2;i<=n;i++) {t=v[i];j=i-1;while(j>0 && v[j]>t){v[j+1]=v[j];j--}v[j+1]=t}
    return n%2 ? v[(n+1)/2] : (v[n/2]+v[n/2+1])/2
}
NR>1 {n++;b[n]=$4;a[n]=$5;r[n]=$6;if($4>bm)bm=$4;if($5>am)am=$5;
       bc+=$7;ac+=$8;bu+=$10;au+=$11}
END {
    printf "Baseline: median %.9f s, max %.9f s, strictly under 3 s %d/%d, checks %d/%d\n",median(b,n),bm,bu,n,bc,5*n
    printf "Candidate: median %.9f s, max %.9f s, strictly under 3 s %d/%d, checks %d/%d\n",median(a,n),am,au,n,ac,5*n
    printf "Median paired baseline/candidate ratio: %.9f; workers=%d\n",median(r,n),$3
}' "$csv"
echo "Timings: $csv; retained reference and final pair: $temp"
