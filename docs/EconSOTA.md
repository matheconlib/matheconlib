# Econ SOTA audit — stable bound, Berge, Topkis, Kakutani/Brouwer, CKK

2026-12-13. Fork-only work; upstream PRs and Palomar submission are Sven's
click, not taken here.

## Matrix

| Front | Label | Evidence | Residual / next flip |
|---|---|---|---|
| Stable size bound `\|Y\|+\|A∩Y\|≤2\|A\|` | candidate-novel generalization, medium-high prior-art risk (2026-12-15 audit) | Merged fork PR #37/#38, main `1c684df`; tight + both hypotheses dropped ⇒ unbounded ratio (Lean test module); checker + brute force in PR body | Referee vs matroid-kernel folk bound (below); equality characterization in contracts form; Palomar package prepared, not submitted |
| Cardinal Topkis bridge | classical formalization (Topkis 1978 → Milgrom–Shannon 1994) | `ComparativeStatics/Topkis.lean`: supermodular ⇒ quasisupermodular, increasing differences ⇒ single crossing, composed with existing `strongSetLE_ofValue`; strictness counterexamples in test module. Supersedes duplicate open fork PR #33/#34 (same content, older bases) | Upstream PR is Sven's click (Bo Cowgill steer) |
| Berge maximum theorem | classical formalization, donor-match | `ForMathlib/Berge.lean` assembled from Mathlib `Upper/LowerHemicontinuous` + tube lemma `IsCompact.mem_prod_nhdsSet_of_forall`; value continuity split into USC (UHC only) / LSC (LHC only) halves; argmax UHC, nonempty compact values; falsifier + positive control in test module | Mathlib has hemicontinuity API but no maximum theorem at pinned rev — upstreamable to Mathlib/MathEconLib, Sven's click |
| Score regret → TV recovery (Brier garbling / log Pinsker / discounted coupling loss) | classical inequalities, candidate-novel API composition | `Probability/ScoreRegretTotalVariation.lean`: general `c·TV² ≤ regret ⇒ TV ≤ sqrt(regret/c)` + bounded-payoff recovery; Brier `(4/n)·TV² ≤ regret` dimension-worsening, binary equality `regret = 2·TV²`, `TV = sqrt(Δ)/2` for `Δ = 2·regret`; log Pinsker `2·TV² ≤ KL` dimension-free (binary reduction + derivative sign); discounted coupling loss `η/((1-γ)(1-γ+γη))` series identity + value-loss bound, monotone in `η`. Controls + axiom pins in test modules | Coupling hypothesis explicit (per-period TV mismatch given, not derived from a garbling kernel); Brier normalization disclosed. Upstream held for Bo Cowgill steer |
| KRN measurable selection + Berge measurable maximizer + Topkis/Bellman monotone measurable optimal policy | classical formalization, candidate-novel bridge composition | `ForMathlib/KuratowskiRyllNardzewski.lean`: UHC + metric codomain ⇒ weak measurability (open = Fσ exhaustion), KRN everywhere-Borel selector into Polish, `Berge.exists_measurable_maximizer_selector`; `DynamicProgramming/BellmanInformationOrder.lean`: information-order Bellman/optimal-value monotonicity, strict value-of-information criterion, exact zero-value characterization; `DynamicProgramming/MonotoneMeasurableOptimalPolicy.lean`: `exists_monotone_measurable_optimal_policy` (measurable + monotone + optimal under unique maximizer). Controls: positive/boundary/falsifier in test modules; axiom pins in `KuratowskiRyllNardzewskiAxioms.lean` | Non-metric codomain killed: UHC ⇏ weak measurability without Fσ opens, no selector claimed. Without unique maximizers, monotone measurable selector not claimed (Topkis set-order + KRN selection need not coincide). Upstream held for Bo Cowgill steer, Sven's click |
| Kakutani / Brouwer donors | classical, definition-match verified | `kakutaniGlicksbergFan` uses Mathlib's `UpperHemicontinuous` — same definition Berge produces for argmax, so Berge∘Kakutani composes with no translation. Schauder donor also present. `ForMathlib/Brouwer.lean`: singleton-valued Kakutani = Brouwer (locally convex form) | None; choose donor by single- vs correspondence-valued |
| Che–Kim–Kojima pseudo-lattice Topkis | formalization target, not novelty | CKK arXiv:1911.06442 (v5, Mar 2026): pseudo-lattice property replaces lattice, MCS + Tarski generalized, mixed/perfect equilibria. Cardinal Topkis conditions on a pseudo-lattice would sit inside/near their framework | Exact pseudo-lattice definition must be transcribed from the paper before any Lean statement (not guessed here); then cardinal⇒ordinal bridge is the same two inequalities as Topkis.lean. Perfect-equilibrium extremal question: no infrastructure, parked |
| Novel econ theorem hunt | one live candidate (stable bound) | See below | Equality case; one-sided hypotheses |

## Referee report: stable bound vs matroid-kernel prior art

- **Gutin–Neary–Yeo, arXiv:2505.24637** (2025, rev. 2026): one-to-one only.
  Stable matching is a maximal matching in the acceptable-pair graph, hence
  ≥ half a maximum (individually rational) matching; equality preferences
  characterized. No contracts, no many-to-many, no choice functions.
- **Matroid kernels (Fleiner 2001) / maximal common independent sets**: a
  kernel is a maximal common independent set of two matroids, and the folk
  bound (Korte–Vygen Prop. 13.26) gives ≥ half a maximum common independent
  set. This is the true ancestor: in the matroid special case our bound —
  including the overlap refinement, whose proof is the same counting — is
  essentially this folk argument. What is *not* in that literature, as far
  as the 2026-12-13 audit found: the statement for stable outcomes under
  substitutable + size-monotone *choice functions* (strictly more general
  than matroid greedy choice; no matroid, no rankings, no finiteness of
  types), and the two hypothesis-sharpness families showing each of
  substitutability / law of aggregate demand is necessary with unbounded
  ratio. Hatfield–Milgrom / Hatfield–Kojima / Hatfield–Kominers give
  existence, lattice, rural-hospitals invariance — no size-vs-IR comparison.
- **Verdict**: keep "candidate-novel generalization, priority not refereed,
  medium-high risk". A referee could reasonably call it a folk generalization;
  the sharpness families and choice-function generality are the defensible
  contribution. Do not upgrade claim language without a referee.
- **Palomar package**: `docs/stable-size-bound/Statement.lean.txt`
  (Mathlib-only restatement) + `docs/stable-size-bound/formalization.yaml`
  (prepared 2026-12-13, sources and folk-bound disclosure included).
  **Not submitted.** Submission needs Sven's explicit yes, exact-commit
  axiom reprint, and statement/proof definition-match check at that commit.

## Novel-hunt residuals (ranked by leverage)

1. **Equality characterization, contracts form**: when does
   `|Y|+|A∩Y|=2|A|` hold? Proof counting forces buyer/seller-chosen sets
   from `A∪Y` to partition with overlap exactly `A` and both counts `=|Y|`
   (exact slack decomposition is fork PR #35/#36 territory — land one,
   close the duplicate). GNY characterize one-to-one; contracts version
   plausibly new but likely elementary corollary of the slack identity.
2. **One-sided hypotheses**: substitutability+LAD on one side only, unit
   demand on the other — does the constant sharpen below 2? Untested;
   falsifier search first (finite checker over small markets).
3. **CKK cardinal bridge**: after transcribing pseudo-lattice definition,
   supermodular+increasing-differences ⇒ pseudo-quasisupermodular+single
   crossing should be the Topkis.lean inequalities verbatim. Formalization
   value, no novelty claim.
4. **Berge∘Kakutani equilibrium assembly**: already landed in substance —
   `GameTheory/Strategic/Existence.lean` proves Nash existence via
   `kakutaniGlicksbergFan` with its own best-response UHC proof. Berge now
   supplies that UHC step generically (argmax of a jointly continuous
   payoff), so a refactor is possible but no new theorem. Not pursued.
