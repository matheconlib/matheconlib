#!/usr/bin/env bash
# Compare flags by market, product, owner and (for fixed moves) price direction.
set -euo pipefail
export LC_ALL=C
[[ $# == 2 ]] || { echo 'Usage: bash compare-supply.sh NATIVE_DIAGNOSTICS REFERENCE_DIAGNOSTICS' >&2; exit 64; }
printf 'comparison,count,native_positive,reference_positive,disagreements,max_absolute_gain_gap\n'
for kind in one-percent screen certificates; do
    awk -F, -v kind="$kind" '
    BEGIN{n=(kind=="one-percent"?4434:(kind=="screen"?2217:76))}
    FNR==1{next}
    {
        key=$1 "," $2 "," $3
        if(kind=="one-percent")key=key "," $4
        val=(kind=="certificates"?$7:$5)+0
        flag=(kind=="certificates"?$8=="true":val>1e-10)
        if(NR==FNR){if(key in result)exit 2; result[key]=flag; gain[key]=val; nr++; pos+=flag; next}
        if(!(key in result))exit 3
        count++; oth+=flag; diff+=(result[key]!=flag)
        gap=gain[key]-val; if(gap<0)gap=-gap
        if(gap>mx)mx=gap
        delete result[key]
    }
    END{if(count!=n||nr!=n)exit 4;printf "%s,%d,%d,%d,%d,%.12g\n",kind,count,pos,oth,diff,mx; if(diff)exit 5}' "$1/supply-$kind.csv" "$2/supply-$kind.csv"
done
