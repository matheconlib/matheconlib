#!/usr/bin/env bash
# Independent two-step fits, rotating worker counts. Test against external endpoints last.
set -euo pipefail
[[ $# == 3 ]] || { echo "Usage: bash bench.sh PYBLP_DATA NEW_REPORT_DIR BUILD_DIR" >&2; exit 64; }
export LC_ALL=C VECLIB_MAXIMUM_THREADS=1
data=$(cd "$1" && pwd)
mkdir -p "$3"
work=$(cd "$3" && pwd)
mkdir "$2"
out=$(cd "$2" && pwd)
cd "$(dirname "$0")"
(cd "$data"; shasum -a 256 -c <<'DATA'
d203985e5caf6fbcf518ef4ca81748b06f749a3822277dddf8e77bc004859a01  blp_products.csv
40d0c6c0fcdaf6ae2b238f89d4ae7674f9419c81191908bd5c0cf86605a05cc8  blp_agents.csv
DATA
)
(cd reference && shasum -a 256 -c checksums.txt)
ref=${REFERENCE_DIR:-"$PWD/reference"}
ref=$(cd "$ref" && pwd)
bash build.sh "$work"
mkdir "$out/logs"
dir=$(mktemp -d "$work/runs.XXXXXXXX")
trap 'rm -rf "$dir"' EXIT
printf 'round,workers,seconds\n' > "$out/timings.csv"
for r in 1 2 3 4 5; do
    case "$r" in
        1|4) order="1 4 7";;
        2|5) order="4 7 1";;
        3)   order="7 1 4";;
    esac
    for n in $order; do
        tag="round-$r-workers-$n"
        "$work/fit" "$data" "$dir/$tag" "$n" carry > "$out/logs/$tag.txt"
        elapsed=$(awk -F 'elapsed=' '/^workers=/{print $2}' "$out/logs/$tag.txt")
        test -n "$elapsed"
        echo "$r,$n,$elapsed" | tee -a "$out/timings.csv"
    done
done
mkdir -p "$dir/ref"
# Optional fresh local reference files use the same naming convention.
for k in 0 1 2; do
    unzip -qo "$ref/step$k.npz" -d "$dir/ref/$k"
done
"$work/fit" "$data" "$out/verified" 7 carry "$dir/ref" | tee "$out/verification.txt"
for run in "$dir"/round-*; do
    cmp "$out/verified/trials.csv" "$run/trials.csv"
    for bin in "$out"/verified/stage*/*.bin; do
        cmp "$bin" "$run/${bin#"$out/verified/"}"
    done
done
# Supply human-readable labels in a separate table. Source labels may contain commas.
cat src/parameters.txt > "$dir/labels"
paste -d, "$dir/labels" "$out/verified/estimates.csv" > "$out/coefficients.csv"
for file in "$ref"/timing*.json; do
    awk -F '[:,]' '/^  "seconds"/ {print $2; exit}' "$file"
done | sort -n > "$dir/baseline"
base=$(sed -n '2p' "$dir/baseline")
echo 'implementation,workers,n,minimum_seconds,median_seconds,maximum_seconds,speedup_vs_pyblp' > "$out/summary.csv"
awk 'NR==1{lo=$1} NR==2{med=$1} END{if(NR!=3)exit 1;printf "PyBLP,1,%d,%.9f,%.9f,%.9f,1.000\n",NR,lo,med,$1}' "$dir/baseline" >> "$out/summary.csv"
for n in 1 4 7; do
    awk -F, -v n="$n" '$2==n {print $3}' "$out/timings.csv" | sort -n |
    awk -v n="$n" -v b="$base" 'NR==1{lo=$1} NR==3{med=$1} END{if(NR!=5||med<=0)exit 1; printf "Native,%d,%d,%.9f,%.9f,%.9f,%.3f\n",n,NR,lo,med,$1,b/med}' >> "$out/summary.csv"
done
echo 'All trial CSVs and all three sets of stage arrays match the verification run byte for byte.' >> "$out/verification.txt"
cat "$out/summary.csv"
