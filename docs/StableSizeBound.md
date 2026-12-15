# A size bound for stable outcomes in matching with contracts

**Author:** Sven Hardy Benson, 2026-12-13.
**Label:** candidate-novel generalization; priority not independently refereed.
**Audit update 2026-12-15:** risk raised to medium-high; Chen–Ghosh
(IJCAI 2011) many-to-many capacity half-bound added as ancestor; see
`docs/EconPriorityAudit.md` for the full audit and corrections.
**Status:** proved in Lean (`MathEconLib/Matching/Contracts/StableSizeBound.lean`),
tightness and hypothesis-sharpness in
`MathEconLibTest/Matching/StableSizeBound.lean`. Palomar package prepared
below; **not submitted** — submission requires Sven's explicit approval.
Upstream MathEconLib PR likewise not opened.

## Theorem

In a many-to-many matching market with contracts where every agent's choice
function is substitutable and satisfies the law of aggregate demand (size
monotonicity), for every stable outcome `A` and every finite individually
rational outcome `Y`,

$$|Y| + |A \cap Y| \le 2|A|.$$

In particular a stable outcome has at least half as many contracts as any
individually rational outcome. No finiteness of agent or contract types is
assumed, only of the two outcomes.

**Proof.** Offer the union menu `A ∪ Y` to everyone. By the law of aggregate
demand and individual rationality of `Y`, buyers choose at least `|Y|`
contracts from `A ∪ Y`, and so do sellers. A contract outside `A` chosen by
both its buyer and its seller from `A ∪ Y` would, by substitutability, still
be chosen by both from `insert z A`, hence would block `A`. So the
buyer-chosen and seller-chosen sets overlap only inside `A`; counting their
union and intersection gives the bound.

**Tightness.** One-to-one market, contracts `m₁w₁, m₁w₂, m₂w₁`, stable
`{m₁w₁}`, individually rational `{m₁w₂, m₂w₁}`: equality holds.

**Both hypotheses are necessary, with unbounded ratio.**

- Substitutability without the law of aggregate demand: one buyer whose
  choice is crowded out by a special contract; stable size `1`,
  individually rational size `n` for every `n`.
- Law of aggregate demand without substitutability: one seller who rejects
  the highest-indexed rival contract whenever the special contract is
  present (removing at most one contract keeps size monotonicity, and every
  blocking set loses its maximal contract); stable size `1`, individually
  rational size `n` for every `n`.

## Prior-art audit (2026-12-13)

- Gutin, Neary & Yeo, *Note on the size of a stable matching*,
  arXiv:2505.24637 (2025): one-to-one markets, every stable matching has at
  least `⌈n/2⌉` pairs where `n` is the largest individually rational
  matching size. No contracts / many-to-many statement, no intersection
  refinement.
- Matching-with-contracts literature (Hatfield–Milgrom 2005;
  Hatfield–Kojima 2010; Hatfield–Kominers 2017 rural hospitals;
  cumulative-offer characterizations): substitutability + law of aggregate
  demand give existence, lattice structure, and contract-count invariance
  across stable outcomes. No size comparison against individually rational
  outcomes found.
- Matroid kernels (Fleiner 2001) and matroid intersection: the folk bound
  that a maximal common independent set of two matroids has at least half
  the size of a maximum one (Korte–Vygen, Proposition 13.26) is the closest
  classical relative. It is stated for maximal common independent sets, not
  for stable outcomes under substitutable, size-monotone choice, and without
  the intersection refinement or the hypothesis-sharpness families.
- Chen & Ghosh, *A market clearing solution for social lending*,
  IJCAI 2011, 152–157: many-to-many, multiunit capacities, ties — "the
  size of any stable assignment is at least half the size of the maximum
  size assignment" (stated as easy). Responsive capacity preferences
  only, no overlap refinement, no IR comparison, no sharpness; but the
  many-to-many half phenomenon was folk-known there. Added 2026-12-15;
  missing from the original audit.
- Searches run: stable-outcome size + individually rational + contracts;
  substitutable + law of aggregate demand + cardinality; matroid kernel
  half-size; maximal common independent set half. No statement of this
  theorem in contracts form was found. Medium-high prior-art risk remains: the
  proof is short and the matroid ancestor is classical, so an expert referee
  could locate a folk version. Claim language must stay "candidate-novel
  generalization" until refereed.

## Palomar package (prepared, not submitted)

Palomar accepts new economics results without an open-problem source; the
statement file may import only Mathlib, so definitions are restated there,
while the proof may depend on MathEconLib.

- Statement (Mathlib-only restatement): `docs/stable-size-bound/Statement.lean.txt`
  — definitions of market, substitutability, size monotonicity, individual
  rationality, stability, and the exact theorem statement. It is kept
  outside the lake libraries so its placeholder proof is never built by CI;
  at submission time it becomes the Palomar statement file verbatim.
- Proof: `MathEconLib.Matching.Market.ncard_add_ncard_inter_le_two_mul_ncard_of_stable`
  in this repository, with tightness/sharpness in the test module.
- Suggested title: "Stable outcomes are at least half as large as
  individually rational outcomes in matching with contracts".
- Suggested description: theorem statement above, tightness, both
  hypotheses necessary with unbounded ratio, Gutin–Neary–Yeo one-to-one
  predecessor and matroid-intersection folk bound disclosed.

## Other candidates assessed

| Candidate | Novelty | Lean feasibility | Verdict |
|---|---|---|---|
| Stable size bound (this) | candidate-novel, medium prior-art risk | done | claim candidate |
| Cardinal Topkis conditions for Che–Kim–Kojima pseudo-lattices | low; likely in or near the paper | medium | formalization, not a claim |
| Che–Kim–Kojima extremal perfect equilibria open question | high if solved | not feasible now; no perfect-equilibrium infrastructure in MathEconLib | park |
