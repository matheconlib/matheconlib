#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
lean --version | grep -F 'version 4.36.0'
cd "$tmp"
lean -DwarningAsError=true --stdin <<'LEAN' | tee axioms.log
import MathEconLib.Matching.Contracts.StableContractCharges
import MathEconLib.Matching.Contracts.StableContractMarket

#print axioms MathEconLib.Matching.ContractSlack.signed_balance
#print axioms MathEconLib.Matching.ContractSlack.nonnegative_balance
#print axioms MathEconLib.Matching.ContractSlack.refined_bound
#print axioms MathEconLib.Matching.ContractSlack.equality_iff
#print axioms MathEconLib.Matching.Market.stable_contract_slack
#print axioms MathEconLib.Matching.Market.stable_contract_overlap_bound
#print axioms MathEconLib.Matching.Market.stable_contract_overlap_eq_iff
#print axioms MathEconLib.Matching.ContractCharges.rejection_capacity
#print axioms MathEconLib.Matching.ContractCharges.rejection_embedding
#print axioms MathEconLib.Matching.ContractCharges.rejection_capacity_on_support
#print axioms MathEconLib.Matching.Market.buyer_refusal_capacity
#print axioms MathEconLib.Matching.Market.seller_refusal_capacity
#print axioms MathEconLib.Matching.Market.stable_refusal_cover
LEAN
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
