# Econ priority audit — stable size bound, blocking vertex cover, hypergraph blockers

2026-12-15 deep audit (supersedes the 2026-12-13 medium-risk notes in
`docs/StableSizeBound.md`, `docs/BlockingVertexCover.md`, `docs/EconSOTA.md`
where they conflict; corrections are marked **Correction**). Fork-only.
Palomar submission and upstream MathEconLib PRs remain Sven Hardy Benson's
explicit click; neither is taken here. Labels are exact: nothing below is
"novel" without the candidate qualifier until independently refereed.

## Verdict matrix

| Result | Label after audit | Prior-art risk | What is defensibly new |
|---|---|---|---|
| Stable bound `\|Y\|+\|A∩Y\|≤2\|A\|`, substitutable + LAD, many-to-many contracts (PR #37/#38) | candidate-novel generalization | **medium-high** (raised) | choice-function generality beyond capacities/matroids, overlap refinement as stated, both hypothesis-sharpness families with unbounded ratio |
| Blocking contracts = vertex cover; fewest blockers = min vertex cover (PR #50) | candidate-novel | medium | exact equivalence from IR pair observations alone; NP-hardness is a written corollary, not formalized |
| Hypergraph blocker realization, rank ≤ \|X\|+1 (PR #41) + rank sharpness + empty-edge impossibility | candidate-novel, elementary | medium-high | exact capacity characterization `\|Y∩(X∪R)\|≤\|X\|`, padded-menu hitting-set equivalence, and proof the rank bound is sharp for fixed baseline |

## 1. Stable size bound

### Ancestors, exact distinctions

- **Gutin–Neary–Yeo, arXiv:2505.24637 (2025, rev. 2026).** One-to-one,
  single-position firms. Theorem 1: every stable matching has at least
  `⌈n/2⌉` pairs, `n` = size of a largest individually rational matching;
  proof is "stable ⇒ maximal matching ⇒ at least half a maximum matching".
  Equality preferences characterized. No contracts, no many-to-many, no
  choice functions.
  **Correction:** the 2026-12-13 audit (PR #37 body, `docs/EconSOTA.md`)
  said the overlap refinement also appears one-to-one in GNY. It does not
  appear as a stated result there; `|Y|+|A∩Y|≤2|A|` is implicit in
  maximal-matching counting but is not their statement. The refinement as
  stated is ours to claim, with the counting ancestry disclosed.
- **Chen–Ghosh, IJCAI 2011, 152–157** (*A market clearing solution for
  social lending*). Many-to-many with multiunit capacities and ties:
  "it is easy to show that the size of any stable assignment is at least
  half the size of the maximum size assignment." This is the closest
  many-to-many ancestor and was **missing** from the 2026-12-13 audit —
  the main reason risk is raised. Distinctions: responsive capacity
  preferences only (a strict special case of substitutable + LAD choice),
  comparison against maximum-size assignment (not against an arbitrary
  individually rational outcome), no overlap refinement, no
  hypothesis-sharpness. It does show the half-bound in many-to-many
  capacity markets was folk-known by 2011, so claim language must never
  suggest the constant or the many-to-many half phenomenon itself is new.
- **Matroid kernels (Fleiner, IPCO 2001) / maximal common independent
  sets.** A kernel is a maximal common independent set of two ordered
  matroids; the folk bound (Korte–Vygen, *Combinatorial Optimization*,
  Prop. 13.26 in the cited edition) gives at least half a maximum common
  independent set. True ancestor of the proof idea. Distinctions:
  matroid greedy choice is a strict special case — matroidal choice
  functions (Yokoi, *SIAM J. Discrete Math.* 33 (2019) 1712–1724;
  METR 2014-32) are substitutable and size-monotone, but substitutable +
  LAD choice need not be matroidal (no matroid constraint, no capacity,
  no rankings assumed here). Not stated for stable outcomes vs IR
  outcomes, no sharpness families.
- **Stable marriage with ties/incomplete lists** (Iwama–Manlove–Miyazaki–
  Morita, ICALP 1999; Halldórsson et al., TCS 306 (2003) 431–447):
  maximum stable matching can be twice a minimum one; max/min stable
  NP-hard to approximate. One-to-one with ties; comparison is stable vs
  stable, not stable vs individually rational. Ancestor of the
  "factor 2" phenomenon, not of the contracts statement.
- **Hatfield–Milgrom (AER 2005), Hatfield–Kojima (2010),
  Hatfield–Kominers (GEB 2017).** Substitutability + LAD give existence,
  lattice structure, rural-hospitals contract-count invariance across
  stable outcomes. No size comparison against IR outcomes found in this
  literature, including the 2025 Handbook survey lane.

### Searches run 2026-12-15

Stable size + contracts + substitutable + LAD + individually rational;
"law of aggregate demand" + stable outcome cardinality; "stable outcome
at least half" matching contracts; matroid kernel half; substitutable +
LAD = matroid characterization. No statement of the theorem in
substitutable-choice contracts form was found. That is absence of
evidence at search depth, not a priority proof.

### Label decision

Keep **candidate-novel generalization**, raise risk to medium-high,
disclose Chen–Ghosh alongside GNY and the matroid folk bound everywhere
the claim is made (done in `docs/StableSizeBound.md` and the Palomar
yaml). A referee calling it a folk generalization is a live possibility;
the defensible contribution is the exact generality (arbitrary
substitutable + LAD choice, no finiteness of types), the overlap
refinement, tightness, and unbounded-ratio sharpness for each
hypothesis separately.

## 2. Blocking contracts = minimum vertex cover

### Ancestors, exact distinctions

- **Lehmann, arXiv:1908.08823 (2019, rev. 2020).** Many-to-many matching
  with contracts in a revealed-preference framework: aggregation to two
  collective choice functions, stable agreements, lattice, linear-time
  algorithm. It does not ask what IR pair observations force about
  blocking contracts; no vertex-cover equivalence, no complexity result.
- **Demuynck–Salman, Theoretical Economics 17 (2022) 1651–1682.**
  Closest NP-hardness-in-revealed-preference-matching relative:
  rationalizability of an observed *aggregate* matching (ELSY test),
  minimum matches to remove (greedy, matroid), minimum types to remove
  NP-complete. Different object: type preferences and a given aggregate
  matching, restoring rationalizability by deletions — not forced
  blockers against a fixed incumbent from pair observations.
- **Biró–Manlove–Mittal (2009), size vs stability.** Given full
  preferences, maximum matching with fewest blocking pairs is NP-hard /
  inapproximable. Different quantifiers: preferences given, matching
  chosen; here observations given, choice function quantified over.
  Minimum-blocking-pairs literature generally does not contain this
  equivalence.
- **Aizerman–Malishevski (1981) / Alkan (2001) / Doğan–Doğan–Yıldız,
  Math. Oper. Res. 46 (2021) 856–868.** Capacity-filling substitutable
  choice has a maximizer-collecting (priority-list) representation. This
  is the ancestor of the *construction* (incumbent-priority quota) in
  both PR #50 and PR #41: a single priority quota is the simplest such
  rule. It does not state the blocker/vertex-cover equivalence, and our
  necessity direction uses only substitutability + LAD, weaker than
  capacity-filling.

### Label decision

Keep **candidate-novel**, medium risk. Searches 2026-12-15 (blocking
contracts + vertex cover + substitutable + aggregate demand; minimum
blocking + revealed preference; hitting set + substitutable choice)
found no statement of the equivalence. The NP-hardness consequence
remains **written only**: identity reduction from vertex cover plus the
Lean equivalence; no complexity theory is formalized, and no document
may say otherwise.

## 3. Hypergraph blocker realization (PR #41)

Statement: fixed baseline `X`, prescribed refusal set `R` against `X`,
observed menus `Y` each individually rational. Rationalizable by a
substitutable + LAD (+ IRC) choice function iff
`|Y ∩ (X ∪ R)| ≤ |X|` for every observed `Y`
(`rationalizable_refusals_iff`). Padding each hyperedge `E`
(`1 ≤ |E| ≤ |X|+1`) with baseline contracts to a menu of size `|X|+1`
makes feasible blocker sets exactly the hitting sets
(`hypergraph_blockers_realization`); rank 2 with one incumbent is the
vertex-cover case (`pair_observations_iff_vertex_cover`).

New in this audit round, both Lean-proved:

- **Rank bound is sharp for fixed baseline**
  (`hypergraph_rank_bound_sharp`): a single edge of size `|X|+2` is
  realized by *no* menu family of any sizes. Smallest case `|X|=1`,
  edge of size 3, also verified by exhaustive finite search over all
  menu families (`scripts/tests/check_observed_contract_rejections.py`).
  Note the bound is per fixed baseline: any finite hypergraph is
  realized by choosing `|X| ≥ rank − 1` first.
- **Empty edge is unrealizable** (`empty_edge_not_realizable`): blocker
  set `V` is always rationalizable but never hits `∅`, so the
  nonemptiness hypothesis cannot be dropped.

Priority: the capacity inequality and quota converse are elementary and
sit next to the Aizerman–Malishevski priority-representation lane; label
**candidate-novel, elementary, medium-high folk risk**. Hitting set /
vertex cover NP-hardness is classical and is not claimed; the theorem
is the exact realization equivalence, not a complexity theorem. This is
a single-choice-function observation problem, not joint stability under
completion.

## 4. Palomar packages (prepared, not submitted)

- Stable bound: `docs/stable-size-bound/Statement.lean.txt` +
  `formalization.yaml` — updated 2026-12-15 with the Chen–Ghosh source,
  the GNY correction, raised risk language, and the standard-axiom list
  (previously `axioms: []`, a gap).
- Blocking vertex cover: `docs/blocking-vertex-cover/Statement.lean.txt`
  + `formalization.yaml` — yaml was missing; added 2026-12-15 mirroring
  the stable package, with Lehmann / Demuynck–Salman / Biró–Manlove–
  Mittal / Aizerman–Malishevski disclosures and NP-hardness labelled
  written-only.
- Neither package is submitted. Submission needs Sven's explicit yes,
  exact-commit axiom reprint, and statement/proof definition-match
  check at that commit.
