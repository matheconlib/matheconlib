#!/usr/bin/env bash
# Axiom audit for research/two-violation-iv: every named theorem uses standard axioms only.
# Run from the repository root with: lake env bash research/two-violation-iv/check.sh
set -euo pipefail
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
lean --version | grep -F 'version 4.36.0'
cd "$tmp"
lean -DwarningAsError=true --stdin <<'LEAN' | tee axioms.log
import MathEconLibExamples.Econometrics.TwoViolationIV

#print axioms MathEconLib.Econometrics.TwoViolationIV.Population.firstStage_eq
#print axioms MathEconLib.Econometrics.TwoViolationIV.Population.reducedForm_eq
#print axioms MathEconLib.Econometrics.TwoViolationIV.Population.late_mem_bounds
#print axioms MathEconLib.Econometrics.TwoViolationIV.exists_population_of_mem_bounds
#print axioms MathEconLib.Econometrics.TwoViolationIV.bounds_nonempty_iff
#print axioms MathEconLib.Econometrics.TwoViolationIV.not_exists_population_of_refuted
#print axioms MathEconLib.Econometrics.TwoViolationIV.lowerBound_pos_iff
#print axioms MathEconLib.Econometrics.TwoViolationIV.naive_sum_excess
#print axioms MathEconLib.Econometrics.TwoViolationIV.naive_sum_excess_pos
#print axioms MathEconLib.Econometrics.TwoViolationIV.example_upperBound
#print axioms MathEconLib.Econometrics.TwoViolationIV.example_lowerBound
LEAN
python3 - <<'PY'
import pathlib, re
expected = {
    'MathEconLib.Econometrics.TwoViolationIV.Population.firstStage_eq',
    'MathEconLib.Econometrics.TwoViolationIV.Population.reducedForm_eq',
    'MathEconLib.Econometrics.TwoViolationIV.Population.late_mem_bounds',
    'MathEconLib.Econometrics.TwoViolationIV.exists_population_of_mem_bounds',
    'MathEconLib.Econometrics.TwoViolationIV.bounds_nonempty_iff',
    'MathEconLib.Econometrics.TwoViolationIV.not_exists_population_of_refuted',
    'MathEconLib.Econometrics.TwoViolationIV.lowerBound_pos_iff',
    'MathEconLib.Econometrics.TwoViolationIV.naive_sum_excess',
    'MathEconLib.Econometrics.TwoViolationIV.naive_sum_excess_pos',
    'MathEconLib.Econometrics.TwoViolationIV.example_upperBound',
    'MathEconLib.Econometrics.TwoViolationIV.example_lowerBound',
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
