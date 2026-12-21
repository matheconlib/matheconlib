#!/usr/bin/env bash
# Use exactly the original integration rule and the fixed warm start for the larger one.
set -euo pipefail
[[ $# == 4 ]] || { echo "Usage: bash sensitivity.sh DATA REPORT_DIR BUILD_DIR DENSE_CSV" >&2; exit 64; }
export VECLIB_MAXIMUM_THREADS=1 SUPPLY_THREADS=7 LC_ALL=C
data=$(cd "$1" && pwd)
out=$(cd "$2" && pwd)
work=$(cd "$3" && pwd)
rich="$work/nodes4096"
mkdir "$rich"
cp "$4" "$rich/blp_agents.csv"
ln -s "$data/blp_products.csv" "$rich/blp_products.csv"
(cd "$rich" && echo '2255ebdb76c2a3f21d4c0139329b3bd7bba714df38d6a67b790efdf1e87c1785  blp_agents.csv' | shasum -a 256 -c)
cd "$(dirname "$0")"
mkdir -p "$out/fit4096" "$out/supply4096" "$out/cross"
"$work/fit" "$rich" "$out/fit4096" 7 carry | tee "$out/fit4096/log.txt"
"$work/supply" "$rich" "$out/fit4096" "$out/supply4096" | tee "$out/supply4096/supply.txt"
# Off-diagonal cells refit only utilities and costs using fixed nonlinear tastes.
"$work/fit" recover "$rich" "$out/verified/theta.bin" "$out/cross/to4096"
"$work/fit" recover "$data" "$out/fit4096/theta.bin" "$out/cross/to200"
for n in 200 4096; do
    src=$data
    if [[ $n == 4096 ]]; then src="$rich"; fi
    x="$out/cross/to$n"
    "$work/supply" "$src" "$x" "$x" | tee "$x/supply.txt"
done
"$work/actions" "$data" "$rich" "$out" | tee "$out/cross/actions.txt"
# Count signs directly. These are numerical gains at the selected prices.
awk -F, 'NR>1 {
    own=($1=="supply"?7:($1=="cross/to4096"?8:($1=="cross/to200"?9:10)))
    for(i=7;i<=10;i++) if(i==own){if($i>1e-10)g++}else{if($i<0)l++;t++}
} END{printf "%d profitable source actions, %d negative gains in %d transfers\n",g,l,t}' "$out/cross/price-actions.csv"
