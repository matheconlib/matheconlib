# Observed contract rejections

A single choice function is observed on a baseline `X`, an arbitrary family of
fixed menus, and all singleton offers against `X`. If the prescribed rejection
set is `R`, the sharp restriction on each fixed menu `Y` is
`|(X ∪ R) ∩ Y| ≤ |X|`. The sufficient construction chooses all contracts
outside `X ∪ R` and uses a single priority quota of `|X|` inside; the priority
places every baseline contract before every prescribed reject. The one-incumbent
pair-data case is exactly a vertex-cover characterization. More generally, one
observation of size `|X| + 1` per edge, using baseline padding, embeds every
nonempty-edge hypergraph of rank at most `|X| + 1`; the possible blockers on
the tested vertices are exactly the hitting sets. Both hypotheses are
sharp: a single edge of size `|X| + 2` is realized by no menu family of
any sizes (`hypergraph_rank_bound_sharp`), and the empty edge is
unrealizable (`empty_edge_not_realizable`). The rank bound is per fixed
baseline; any finite hypergraph is realized by choosing `|X| >= rank - 1`
first. Label: candidate-novel, elementary, medium-high folk risk; deep
priority audit in `docs/EconPriorityAudit.md`. No complexity claim.

The finite-menu representation is needed for the constructive converse. The
necessary bound also applies to the existing `ChoiceFunction` via the exact
finite-menu adapter. This does not assert market-level stability under joint
completion or replace the library's separate `JointPreservation` result.

Replay with the repository's pinned Lean version:

```sh
lake exe cache get
lake build MathEconLib.Matching.Contracts.ObservedContractRejections
lake env bash research/observed-contract-rejections/check.sh
```

The theorem is the hitting-set equivalence, not a complexity or optimization theorem.
The checker imports the published module and audits 26 named proofs.
Finite controls (positive capacity/hitting cases, exhaustive rank
`|X| + 2` falsifier, empty-edge boundary):
`python3 scripts/tests/check_observed_contract_rejections.py` (also
under `python3 -O`).
