#!/usr/bin/env bash
set -euo pipefail
result="$(mktemp)"
trap 'rm -f "$result"' EXIT
lean --version | grep -F 'version 4.36.0'
lean -DwarningAsError=true --stdin <<'LEAN' | tee "$result"
import MathEconLib.Matching.Contracts.ObservedContractRejections
#print axioms MathEconLib.Matching.ObservedContractRejections.accepted_core
#print axioms MathEconLib.Matching.ObservedContractRejections.observed_capacity
#print axioms MathEconLib.Matching.ObservedContractRejections.rank_lt_rank
#print axioms MathEconLib.Matching.ObservedContractRejections.rank_lt_card
#print axioms MathEconLib.Matching.ObservedContractRejections.rank_injOn
#print axioms MathEconLib.Matching.ObservedContractRejections.rank_image
#print axioms MathEconLib.Matching.ObservedContractRejections.card_prefix
#print axioms MathEconLib.Matching.ObservedContractRejections.quota_isChoice
#print axioms MathEconLib.Matching.ObservedContractRejections.quota_substitutes
#print axioms MathEconLib.Matching.ObservedContractRejections.card_quotaChoice
#print axioms MathEconLib.Matching.ObservedContractRejections.quota_lad
#print axioms MathEconLib.Matching.ObservedContractRejections.quota_ir_of_card
#print axioms MathEconLib.Matching.ObservedContractRejections.irrelevance_of_substitutes_lad
#print axioms MathEconLib.Matching.ObservedContractRejections.quota_refusal_iff
#print axioms MathEconLib.Matching.ObservedContractRejections.rationalizable_refusals_iff
#print axioms MathEconLib.Matching.ObservedContractRejections.pair_observations_iff_vertex_cover
#print axioms MathEconLib.Matching.ObservedContractRejections.finite_choice
#print axioms MathEconLib.Matching.ObservedContractRejections.mem_menuChoice
#print axioms MathEconLib.Matching.ObservedContractRejections.card_menuChoice
#print axioms MathEconLib.Matching.ObservedContractRejections.menuChoice_isChoice
#print axioms MathEconLib.Matching.ObservedContractRejections.menuChoice_substitutes
#print axioms MathEconLib.Matching.ObservedContractRejections.menuChoice_aggregateDemand
#print axioms MathEconLib.Matching.ObservedContractRejections.observed_capacity_of_choiceFunction
#print axioms MathEconLib.Matching.ObservedContractRejections.hypergraph_blockers_realization
#print axioms MathEconLib.Matching.ObservedContractRejections.hypergraph_rank_bound_sharp
#print axioms MathEconLib.Matching.ObservedContractRejections.empty_edge_not_realizable
LEAN
python3 - "$result" <<'PY'
import pathlib
import re
import sys

wanted = set("""
MathEconLib.Matching.ObservedContractRejections.accepted_core
MathEconLib.Matching.ObservedContractRejections.observed_capacity
MathEconLib.Matching.ObservedContractRejections.rank_lt_rank
MathEconLib.Matching.ObservedContractRejections.rank_lt_card
MathEconLib.Matching.ObservedContractRejections.rank_injOn
MathEconLib.Matching.ObservedContractRejections.rank_image
MathEconLib.Matching.ObservedContractRejections.card_prefix
MathEconLib.Matching.ObservedContractRejections.quota_isChoice
MathEconLib.Matching.ObservedContractRejections.quota_substitutes
MathEconLib.Matching.ObservedContractRejections.card_quotaChoice
MathEconLib.Matching.ObservedContractRejections.quota_lad
MathEconLib.Matching.ObservedContractRejections.quota_ir_of_card
MathEconLib.Matching.ObservedContractRejections.irrelevance_of_substitutes_lad
MathEconLib.Matching.ObservedContractRejections.quota_refusal_iff
MathEconLib.Matching.ObservedContractRejections.rationalizable_refusals_iff
MathEconLib.Matching.ObservedContractRejections.pair_observations_iff_vertex_cover
MathEconLib.Matching.ObservedContractRejections.finite_choice
MathEconLib.Matching.ObservedContractRejections.mem_menuChoice
MathEconLib.Matching.ObservedContractRejections.card_menuChoice
MathEconLib.Matching.ObservedContractRejections.menuChoice_isChoice
MathEconLib.Matching.ObservedContractRejections.menuChoice_substitutes
MathEconLib.Matching.ObservedContractRejections.menuChoice_aggregateDemand
MathEconLib.Matching.ObservedContractRejections.observed_capacity_of_choiceFunction
MathEconLib.Matching.ObservedContractRejections.hypergraph_blockers_realization
MathEconLib.Matching.ObservedContractRejections.hypergraph_rank_bound_sharp
MathEconLib.Matching.ObservedContractRejections.empty_edge_not_realizable
""".split())
rows = re.findall(
    r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
    pathlib.Path(sys.argv[1]).read_text(),
)
assert len(rows) == len(wanted) and {n for n, _ in rows} == wanted
standard = {"propext", "Classical.choice", "Quot.sound"}
for name, ax in rows:
    unexpected = {a.strip() for a in ax.split(",") if a.strip()} - standard
    assert not unexpected, (name, unexpected)
print(f"{len(wanted)} named transitive axiom audits: standard only")
PY
