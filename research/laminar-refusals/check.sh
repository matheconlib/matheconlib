#!/usr/bin/env bash
# Axiom audit for research/laminar-refusals: every named theorem uses standard axioms only.
# Run from the repository root with: lake env bash research/laminar-refusals/check.sh
set -euo pipefail
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
lean --version | grep -F 'version 4.36.0'
cd "$tmp"
lean -DwarningAsError=true --stdin <<'LEAN' | tee axioms.log
import MathEconLib.Matching.Contracts.LaminarRefusals

#print axioms MathEconLib.Matching.LaminarRefusals.card_inter_sup_le
#print axioms MathEconLib.Matching.LaminarRefusals.exists_insert_of_card_lt
#print axioms MathEconLib.Matching.LaminarRefusals.greedy_spec
#print axioms MathEconLib.Matching.LaminarRefusals.greedy_optimal
#print axioms MathEconLib.Matching.LaminarRefusals.greedy_cheapest_acceptances
#print axioms MathEconLib.Matching.LaminarRefusals.capacity_iff_budget
#print axioms MathEconLib.Matching.LaminarRefusals.feasible_menuBudgets_iff
#print axioms MathEconLib.Matching.LaminarRefusals.crossing_greedy_suboptimal
#print axioms MathEconLib.Matching.LaminarRefusals.triangle_feasible_iff
#print axioms MathEconLib.Matching.LaminarRefusals.laminarFamily_iff_augmentable
LEAN
python3 - <<'PY'
import pathlib, re
expected = {
    'MathEconLib.Matching.LaminarRefusals.card_inter_sup_le',
    'MathEconLib.Matching.LaminarRefusals.exists_insert_of_card_lt',
    'MathEconLib.Matching.LaminarRefusals.greedy_spec',
    'MathEconLib.Matching.LaminarRefusals.greedy_optimal',
    'MathEconLib.Matching.LaminarRefusals.greedy_cheapest_acceptances',
    'MathEconLib.Matching.LaminarRefusals.capacity_iff_budget',
    'MathEconLib.Matching.LaminarRefusals.feasible_menuBudgets_iff',
    'MathEconLib.Matching.LaminarRefusals.crossing_greedy_suboptimal',
    'MathEconLib.Matching.LaminarRefusals.triangle_feasible_iff',
    'MathEconLib.Matching.LaminarRefusals.laminarFamily_iff_augmentable',
}
log = pathlib.Path('axioms.log').read_text()
rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log)
if len(rows) != len(expected) or {k for k, _ in rows} != expected:
    raise SystemExit('missing or duplicate declarations')
for k, s in rows:
    if not set(s.replace(' ', '').replace('\n', '').split(',')) - {''} <= {'propext', 'Classical.choice', 'Quot.sound'}:
        raise SystemExit((k, s))
print(f'{len(rows)} named transitive axiom audits: standard only')
PY
