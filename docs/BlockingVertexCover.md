# Fewest blocking contracts is a minimum vertex cover

Status: Lean equivalence certified in
`MathEconLib/Matching/Contracts/BlockingVertexCover.lean` (both directions,
standard axioms). Complexity consequence **written, not formalized in Lean**.
Label: candidate-novel, priority not independently refereed. No Palomar or
upstream submission.

## Setup

One firm, one incumbent contract `none`, contracts `some v` for `v : V`
(finite, linearly ordered), workers always accept. Contract `some v`
**blocks** the incumbent outcome iff the firm chooses it from
`{none, some v}`. The analyst observes individually rational pair outcomes:
for each observed pair `e = {u, v}` (`u ≠ v`), the firm chooses both
contracts from the menu `some '' e`. The firm's choice function is
substitutable (arbitrary-superset form; on finite types this is
Hatfield–Kojima Definition 2) and satisfies the law of aggregate demand
(size monotonicity).

## Theorem (Lean)

`exists_consistent_blockingSet_eq_iff`: a set `K` of contracts is the
blocking set of a consistent (substitutable + aggregate demand +
pair-accepting) choice function **iff** `K` is a vertex cover of the
observed pairs. Hence (`achievable_blocking_cardinalities`) the achievable
blocking-set cardinalities are exactly the vertex-cover cardinalities, and
the fewest possible blocking contracts is a minimum vertex cover.
`triangle_forces_two_blockers`: the triangle `{{0,1},{1,2},{0,2}}` forces
two blockers although each pair alone forces one.

Necessity is the counting argument: if neither endpoint of an observed
pair blocked, substitutability keeps both unchosen from
`{none, some u, some v}` (at most one chosen), while aggregate demand plus
pair acceptance force at least two. Sufficiency is `coverChoice K`:
incumbent and `K`-contracts always chosen; outside `K`, only the least
outside contract on the menu, and only when the incumbent is absent — the
last clause is exactly what aggregate demand forces, and it is what makes
every cover, not just minimal ones, exactly realizable.

Both hypotheses are load-bearing (checker falsifiers in
`scripts/tests/check_blocking_vertex_cover.py`): dropping aggregate demand,
"accept pairs, incumbent crowds out everything" is substitutable with zero
blockers; dropping substitutability, "choose everything except against the
incumbent alone" is size-monotone with zero blockers. The pair hypothesis
`u ≠ v` is also load-bearing: a singleton observation `{u}` is accepted
trivially and forces nothing, while the vertex-cover predicate would force
`u ∈ K`.

## Complexity (written)

Decision problem **BLOCKING-AT-MOST**: given a finite vertex set `V`, a list
`E` of two-element subsets (the observed pairs), and `k`, does some
consistent choice function have at most `k` blocking contracts?
`hasBlockingAtMost_iff_hasVertexCoverAtMost` is the exact reduction
interface: the identity map `(E, k) ↦ (E, k)` sends vertex-cover instances
to blocking instances with the same yes/no answer. The identity map is
polynomial-time, and vertex cover is NP-hard (Karp 1972), so
BLOCKING-AT-MOST is **NP-hard**, even with one firm, one incumbent
contract, and workers who always accept.

No NP-**membership** claim: the input contains no encoding of a choice
function, and a naive certificate (the chosen set for every menu) is
exponential in `|V|`. Whether a succinct certificate always exists is left
open; do not quote this as NP-complete.

## Prior art and priority risk (audit 2026-12-13, medium)

- Lehmann, *Revealed Preferences for Matching with Contracts*,
  arXiv:1908.08823: stable agreements in a revealed-preference framework;
  does not ask what pair observations alone force about blocking contracts.
- Demuynck–Salman, *On the revealed preference analysis of stable
  aggregate matchings*, Theoretical Economics 17 (2022) 1651–1682:
  rationalizability of an observed aggregate matching, minimum matches /
  types to remove (the latter NP-complete). Different object: preferences
  over types and a given aggregate matching, not pair observations
  constraining one firm's substitutable aggregate-demand choice against a
  fixed incumbent. Closest NP-hardness-in-revealed-preference-matching
  relative; cite and distinguish.
- Minimum-blocking-pairs literature (counting/minimizing blocking pairs of
  a *given* matching, e.g. in roommates/marriage markets) is a different
  problem: there preferences are known and the matching varies; here the
  choice function is unknown, observations constrain it, and the blocking
  set of the fixed incumbent outcome varies over rationalizations. This is
  the main confusion/priority risk and must be distinguished in any writeup.
- Fork PR #41 (hypergraph blocker sets) generalizes the rank-two,
  one-incumbent statement to bounded-rank hypergraph hitting sets; this
  file is the vertex-cover specialization with the complexity interface.

## Verification

- `lake build MathEconLib.Matching.Contracts.BlockingVertexCover` exit 0,
  `-DwarningAsError` clean; `#print axioms` on
  `exists_consistent_blockingSet_eq_iff`,
  `achievable_blocking_cardinalities`,
  `hasBlockingAtMost_iff_hasVertexCoverAtMost`,
  `triangle_forces_two_blockers`: `propext`, `Classical.choice`,
  `Quot.sound` only.
- `python3 scripts/tests/check_blocking_vertex_cover.py` and under
  `python3 -O`: PASS (all graphs on ≤4 vertices, all covers realized by
  `coverChoice` verified substitutable/size-monotone/pair-accepting over
  all menus; triangle falsifier; both hypothesis-dropping falsifiers;
  empty/single-pair boundaries).
