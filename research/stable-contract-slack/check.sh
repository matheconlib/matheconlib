#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp "$src"/*.lean "$tmp"
cd "$tmp"
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
lean --version | grep -F 'version 4.36.0'
for f in StableContractSlack StableContractMarket StableContractCharges; do
  if grep -En '\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|constant)[[:space:]]' "$f.lean"; then exit 1; fi
  lean -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
done
python3 - <<'PY'
import pathlib,re
prefix = 'MathEconLib.Matching.'
expected = {
    prefix+'ContractSlack.'+name for name in
    ('signed_balance','nonnegative_balance','refined_bound','equality_iff')
} | {
    prefix+'Market.'+name for name in
    ('stable_contract_slack','stable_contract_overlap_bound','stable_contract_overlap_eq_iff')
} | {
    prefix+'ContractCharges.'+name for name in
    ('rejection_capacity','rejection_embedding','rejection_capacity_on_support')
} | {
    prefix+'Market.'+name for name in
    ('buyer_refusal_capacity','seller_refusal_capacity','stable_refusal_cover')
}
logs = '\n'.join(p.read_text() for p in pathlib.Path('.').glob('*.log'))
rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", logs)
if len(rows) != len(expected) or {k for k,_ in rows} != expected:
    raise SystemExit('missing or duplicate declarations')
for k,s in rows:
    if not set(s.replace(' ','').replace('\n','').split(',')) - {''} <= {'propext','Classical.choice','Quot.sound'}:
        raise SystemExit((k,s))
print('13 named transitive axiom audits: standard only')
PY
python3 "$src/replay.py" > normal.out
python3 -O "$src/replay.py" > optimized.out
diff -u normal.out optimized.out
cat normal.out
echo STABLE_CONTRACT_SLACK_EXIT=0
