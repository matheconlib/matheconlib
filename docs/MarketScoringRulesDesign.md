# Package 38: market scoring rules — proof obligations and regression cases

Status: design companion to upstream [#483](https://github.com/matheconlib/matheconlib/issues/483), [#397 package 38](https://github.com/matheconlib/matheconlib/issues/397), and [#354](https://github.com/matheconlib/matheconlib/issues/354). This is not a Lean implementation. Do not introduce a second scoring-rule carrier or merge a foundational API before design agreement.

## Minimal theorem set

Use the proposed `ScoringRule D` on admissible probability laws and the integrability guard from #354. Denote expected score by E(p,q), regret by R(p,q)=E(p,p)-E(p,q), and incremental settlement by pay(r,q,y)=S(q,y)-S(r,y). Fix the trader's belief p and incumbent r independently of the submitted q.

1. Integrability: pay(r,q,·) is integrable under p by subtraction of the two integrable scores.
2. Expected settlement: integral_sub yields E(p,q)-E(p,r).
3. **Exact incentive gap:** expected settlement = R(p,r)-R(p,q). This is an algebraic identity under the integrability assumption, not propriety. Subtracting the expected payment of q from that of p gives exactly R(p,q). Under propriety this is nonnegative; strict propriety gives strict inequality for q ≠ p. At q=r the expected and realized payment are zero.
4. Telescoping: for reports u : ℕ → D and n : ℕ, the sum over Finset.range n of pay(u t,u (t+1),y) equals S(u n,y)-S(u 0,y). Prefer the existing Mathlib `Finset.sum_range_sub` (additive counterpart of `prod_range_div`); use `Finset.sum_range_succ` induction only if the direct import/signature does not fit. See the prior-art audit below. Only the first n+1 reports matter. n=0 is included.
5. Outcome-wise net subsidy: if every S(q,y) ≤ B(y), the preceding total is ≤ B(y)-S(u 0,y). No expectation, propriety, or integrability is needed for the pointwise telescoping/bound. If a uniform scalar bound K holds for every y, it is also a bound on the realized net payout. Do not confuse gross payouts, margin, or individual trader exposure with net payout.
6. Optional later sharpening: for a nonempty finite outcome space and an attainable maximizing report at each y, the least outcome-independent bound is max_y (B(y)-S(r,y)) when B(y)=max_q S(q,y). Attainability matters for sharpness; no need for an abstract supremum API in the initial PR.

## Concrete Brier contracts

Binary event with q = probability of outcome true. Under the roadmap normalization:

- S(q,true) = 1 - 2(1-q)^2
- S(q,false) = 1 - 2q^2
- E(p,q) = 1 - 2[p(1-p)+(p-q)^2]
- R(p,q) = 2(p-q)^2

Hence expected incremental payment is 2[(p-r)^2-(p-q)^2]. For r=2/5, p=7/10:

| q | true settlement | false settlement | expected at p |
| --- | ---: | ---: | ---: |
| 2/5 | 0 | 0 | 0 |
| 3/5 | 2/5 | -2/5 | 4/25 |
| 7/10 | 27/50 | -33/50 | 9/50 |
| 9/10 | 7/10 | -13/10 | 1/10 |
| 1 | 18/25 | -42/25 | 0 |

For the 2/5 → 7/10 → 3/5 path, the second update pays -7/50 on true, +13/50 on false. The combined payouts are +2/5 and -2/5, matching the direct update. Note that q=1 ties doing nothing in expected payment at p=7/10, but does not tie truthful reporting.

Since S(q,y)≤1, from arbitrary initial r∈[0,1] the sharp net bound is max(2r², 2(1-r)²): a final certain correct forecast attains the relevant bound. Uniform r=1/2 gives the minimax initialization and sharp subsidy 1/2. A positive monetary multiplier b scales every payment, incentive gap, and subsidy bound by b. No claim about LMSR follows.

## Lean integration plan (provisional, not elaborated)

- After #354 agreement, use the actual `ScoringRule.expectedScore`, `regret`, `IsProper`, `IsStrictlyProper` names and integrability projections. The exact binder names and import should follow the merged foundation, not this note.
- Algebraic payment/telescoping lemmas can take a real-valued score without propriety; expected comparisons use the pairwise guard. Avoid unnecessary market structures and arbitrary history types; use the existing telescoping-sum theorem rather than introducing a generic duplicate.
- The finite worked example should use package 3's Brier theorem, `FinDist.expect_eq_integral`, `FinDist.integrable_toMeasure`, and the simplex measure bridge in `Probability/FinDist/Measure.lean`. Use exact rational values and `norm_num`/ `ring` for regression cases when suitable; exercise named theorems rather than only evaluating a duplicated formula.
- Pin literal expected settlement, regret identity, strict uniqueness, n=0 telescoping, and the bound direction in the scoring-rule tests. Include the binary example as a checked application after the foundations and Brier API exist. No changes to existing API pins.
- Verify import regeneration, `lake build`, and proof integrity on the real target revision. The design note itself has not been Lean-checked.

## Economic scope

Risk-neutral trader, isolated trade, fixed outcome law across reports, unrestricted admissible reports, and exact settlement. Budget-constrained or risk-averse traders, repeated strategic interactions, fees, endogenous outcomes, and LMSR/cost-function duality are excluded. The expected payment is not a guaranteed realized profit.

Reference: Robin Hanson (2003), *Combinatorial Information Market Design*, Information Systems Frontiers 5, 107–119, [paper](https://mason.gmu.edu/~rhanson/combobet.pdf). This note follows the theorem scope of upstream package 38; it is not a formalization of the entire paper.

## Robustness extension: finite-simplex sharpness

This is a mathematical derivation for the full nonempty finite simplex, not a new API proposal. For n≥1 outcomes and simplex report q, the Brier reward at outcome y is S(q,y)=1−||q−e_y||², with e_y the point mass at y. Thus its maximum is exactly 1 and attained at e_y. For incumbent r, the sharp outcome-wise net settlement bound is ||r−e_y||². The uniform-over-outcomes sharp bound is

K(r)=1+∑ᵢrᵢ²−2 minᵢ rᵢ.

Choose an outcome minimizing rᵢ and finish at its point mass to attain the bound in one trade. Telescoping proves no path can exceed it. For n≥1, with u uniform,

K(r)−(1−1/n) = ||r−u||² + 2(1/n−minᵢrᵢ) ≥ 0.

The first term is zero only at u and the second is nonnegative since the minimum cannot exceed the mean. Uniform initialization therefore uniquely minimizes the worst-case subsidy, with value 1−1/n. The n=1 case gives zero, not an exception. This sharpness argument requires all point masses admissible and every outcome considered possible for liability purposes; otherwise the formula remains an upper bound, not necessarily attainable. This is an optional Brier application after package 3, not a prerequisite for the general package 38 identities.

## Economic adversarial cases

- **Gross versus net:** alternate the binary reports 0 and 1, starting and finishing at 0. Conditional on outcome true, each pair of trades pays +2 and −2. After m pairs net settlement is zero, but gross positive payments total 2m. A bounded net subsidy is not a gross payout or collateral guarantee, even for bounded Brier scores.
- **Risk aversion:** for p=0.7 and r=0.4, use utility u(x)=x−x²/4, strictly increasing on the interior of [−2,2] and strictly concave. Truthful q=0.7 has expected monetary payment 0.18 but expected utility 0.0963. Reporting q=0.6 has expected monetary payment 0.16 but expected utility 0.12. Thus strict properness of a monetary score is not strict propriety of its utility-transformed payments.
- **Fees:** a fixed fee of 0.20 assessed only when a trader updates makes the best gross expected gain 0.18 insufficient to justify trading. No fee is assessed for abstention. Truthful reporting is still the best submitted forecast conditional on incurring the same fee, but truthful participation need not be optimal.
- **Constrained reports:** retain p in the scoring-rule domain D, but restrict feasible submissions to a subset A of D. If p is excluded from A, the exact identity selects a feasible regret minimizer, if one exists. With p=1/2, incumbent r=1/4 and A={1/4,3/4}, both reports tie. With A=(0,1/2), each q in A can be improved by reporting (q+1/2)/2, so no maximizer exists. These examples restrict trades, not the underlying domain on which propriety and regret are defined.
- **Dynamic strategic dependence:** a trader with p=0.7 and initial r=0.4 trades twice, with an intervening agent deterministically reporting 1−q after the trader's first report q. The trader's last optimal report is p. Their combined expected payment is 2[(p−r)²−(p−q)²+(p−(1−q))²]. First reporting p yields 0.50, while first reporting 1 yields 0.98. This deliberately stylized response policy demonstrates why myopic truthfulness does not imply dynamic incentive compatibility.
- **Weak propriety:** a constant score is proper but all reports tie. Strict propriety is necessary for the asserted unique optimum, not for the expected-payment identity or telescoping.
- **Domain and integrability:** all reports compared must be admissible; all relevant score functions must be integrable under the fixed belief. A totalized integral of a nonintegrable function is not a substitute for an expected payoff. Extended-real log scores with boundary zeros need separate treatment; subtracting two negative infinities is undefined.

## Executable regression evidence

Run from the repository root:

```sh
python3 -m unittest discover -s docs -p test_market_scoring_rules.py -v
```

The separate Python standard-library reference model uses exact rational arithmetic. It exhaustively checks the denominator-four simplex grids of sizes one through four (46,376 belief/incumbent/report triples), 3,905 binary paths with zero through four updates at both outcomes, the sharp bound and uniform minimax cases, the documented rational payouts, and selected assumption failures. The grid is intentionally finite, so this is regression evidence rather than a general proof or validation of Lean declarations. The dynamic counterexample is also checked directly by summing the first and last payments at each outcome. Additional tests check the two exact risk-utility values, ties and an improving sequence in a restricted feasible set, and expected-payment linearity, offset cancellation and telescoping for an arbitrary nonproper score table. The improving sequence is illustrative; the preceding analytical argument establishes nonattainment. The Python file is not a production trading implementation or a replacement for the library's normal CI. Once #354 is agreed, transfer these contracts to the checked Lean application without introducing a parallel scoring-rule abstraction.

## Self-referee disposition

Review of the design and reference tests, not independent maintainer approval. The algebraic regret identity, telescoping, sharp finite-simplex bound and unique uniform minimax initialization are correct under their stated hypotheses. The finite-simplex sharpening should remain a separately scoped worked application of package 3 and package 38; do not broaden the general API solely to accommodate it.

Reproduced the original five tests against Git blob 15769ff3616907d476bb83da1d0f3dec76d1ef28. The revised eight tests passed locally against blob 799c7605df713335c939634bdc326a7414e5168e (Python 3.10+ required for zip(strict=True)). The numerical assertions do not establish general theorems or cover the measurable-space integrability contract. No Lean build or proof-integrity result is claimed. Before upstream implementation, obtain design agreement on #354 and #483, then verify the actual API, prove the general lemmas, and add a named Lean application. Do not substitute this self-review for the required maintainer review.

## Repository prior-art audit (2026-12-07)

Pinned upstream main: [6795adb](https://github.com/matheconlib/matheconlib/tree/6795adb2db3a7ee7295d4c6481c13b06a95d4527). Fork main: [537cd50](https://github.com/Svyable/matheconlib/tree/537cd50cf604f5e251f7d2931f8ec936d030aa2b). Reviewed recursive trees of both repositories, targeted GitHub code searches (Brier, LMSR, scoring rule, prediction market, telescop, sum_range_sub, misreportLoss, AffineMenu as applicable), source declarations in relevant modules, issue/PR search, and selected pinned Mathlib sources. No direct market-scoring or Brier implementation was found in the inspected main branches. Indexed search is not exhaustive and this is not a claim of novelty or absence across all branches/history. The fork is behind upstream in relevant modules; refresh against upstream before implementing. No duplicate design issue should be opened: #354, #397 and #483 already cover this work.

| Existing source / declaration | Reuse decision |
| --- | --- |
| [FinDist.Basic](https://github.com/matheconlib/matheconlib/blob/6795adb2db3a7ee7295d4c6481c13b06a95d4527/MathEconLib/Probability/FinDist/Basic.lean): `FinDist` is an abbreviation for `stdSimplex ℝ α`; `nonneg`, `sum_one`, `pmf_le_one`, `pure`, `pure_pmf`, `uniform`, `uniform_pmf`, `sum_pmf_two` | Construct the sharpness witnesses and uniform initial distribution with existing definitions; no second simplex or Bernoulli carrier. |
| [FinDist.Expect](https://github.com/matheconlib/matheconlib/blob/6795adb2db3a7ee7295d4c6481c13b06a95d4527/MathEconLib/Probability/FinDist/Expect.lean): `expect_eq_sum`, `expect_add`, `expect_smul`, `expect_const`, `expect_pure`, `expect_mono`, `expect_mixture` | Reuse finite expectation algebra; no named subtraction lemma found in this file, derive locally or use the measure bridge. |
| [FinDist.Measure](https://github.com/matheconlib/matheconlib/blob/6795adb2db3a7ee7295d4c6481c13b06a95d4527/MathEconLib/Probability/FinDist/Measure.lean): `expect_eq_integral`, `integrable_toMeasure`, `toMeasure_eq_equivStdSimplex_symm` and [ForMathlib.ProbabilityMeasure](https://github.com/matheconlib/matheconlib/blob/6795adb2db3a7ee7295d4c6481c13b06a95d4527/MathEconLib/ForMathlib/ProbabilityMeasure.lean): `ProbabilityMeasure.equivStdSimplex` | Bridge finite examples to the proposed measurable scoring-rule API. Respect discrete/measurable-singleton and integrability hypotheses. |
| [Mathlib Bochner.Basic](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean): `integral_sub` | General expected settlement follows by subtraction of integrable functions, not by finite sums or totalized integrals without guards. |
| [Mathlib Finset.Basic](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean): `prod_range_div` with `@[to_additive]` generating `Finset.sum_range_sub` | Direct telescoping proof candidate for u : ℕ → D, including n=0. No new generic telescoping lemma. The additive name is inferred from the source attribute, not elaborated locally. |
| [OrderStatistics](https://github.com/matheconlib/matheconlib/blob/6795adb2db3a7ee7295d4c6481c13b06a95d4527/MathEconLib/Statistics/OrderStatistics.lean#L469-L471): `Finset.sum_Ico_sub` | Confirmed upstream usage of existing interval telescoping. Prefer range variant; interval variant is an alternative. |
| [Choice.Value](https://github.com/matheconlib/matheconlib/blob/6795adb2db3a7ee7295d4c6481c13b06a95d4527/MathEconLib/Choice/Value.lean): `ChoiceFunction.ofValue`, `mem_ofValue`; [Choice.Maximizers](https://github.com/matheconlib/matheconlib/blob/6795adb2db3a7ee7295d4c6481c13b06a95d4527/MathEconLib/Choice/Maximizers.lean) | Optional client for the best-report correspondence, retains ties and permits empty choice. Do not add a second argmax carrier or assert attainment for arbitrary feasible sets. |
| [BayesianIC](https://github.com/matheconlib/matheconlib/blob/6795adb2db3a7ee7295d4c6481c13b06a95d4527/MathEconLib/Mechanism/Core/BayesianIC.lean#L63-L89): `IsBICOn`, `isBICOn_iff` | Existing convention: integrability for every true-type/report pair, beliefs fixed under deviations. Follow #354 rather than force single-trade settlement into Bayesian IC or assert an equilibrium result. |
| [Quiver.Path.Potential](https://github.com/matheconlib/matheconlib/blob/6795adb2db3a7ee7295d4c6481c13b06a95d4527/MathEconLib/ForMathlib/Combinatorics/Quiver/Path/Potential.lean): `Path.sub_le_addWeight`, `hasNoNegativeCycle_of_potential`, `Complete.path` | Related path-potential precedent, not necessary for range telescoping. A market edge is an exact potential difference, stronger than a potential inequality. No new quiver dependency; revisit only for genuinely restricted-path clients. |
| [Mechanism.CyclicMonotonicity](https://github.com/matheconlib/matheconlib/blob/6795adb2db3a7ee7295d4c6481c13b06a95d4527/MathEconLib/Mechanism/CyclicMonotonicity.lean): `misreportLoss`, `truthful_iff_sub_le_misreportLoss` | Related incentive inequalities, not scoring-rule regret. Do not redefine or import Rochet machinery for the first theorem. |
| [Decision.RiskAversion](https://github.com/matheconlib/matheconlib/blob/6795adb2db3a7ee7295d4c6481c13b06a95d4527/MathEconLib/Decision/RiskAversion.lean): `LotteryRiskAverse`, `lotteryRiskAverse_iff_concaveOn`; [Decision.CertaintyEquivalent](https://github.com/matheconlib/matheconlib/blob/6795adb2db3a7ee7295d4c6481c13b06a95d4527/MathEconLib/Decision/CertaintyEquivalent.lean) | Reuse if roadmap package 34 needs risk-preference results. The explicit counterexample needs only finite expectation and concavity, not a new risk model. CertaintyEquivalent is upstream-only relative to the inspected fork. |
| [DESIGN.md](https://github.com/matheconlib/matheconlib/blob/6795adb2db3a7ee7295d4c6481c13b06a95d4527/DESIGN.md#share-affine-menus-across-bidding-and-screening-problems): proposed `AffineMenu` | Respect unrestricted real slopes in binary scores; this is a design sketch, not a discovered compiled API. No allocation-probability restriction on score differences. |
| [FinDist.AffineObservation](https://github.com/matheconlib/matheconlib/blob/6795adb2db3a7ee7295d4c6481c13b06a95d4527/MathEconLib/Probability/FinDist/AffineObservation.lean): `observe_mixture`, `isMixture_observe_iff_scores`; [#476](https://github.com/matheconlib/matheconlib/issues/476) | Adjacent finite information-order work, not proper scoring rules. Coordinate future package 15; no dependency for package 38. |

Minimal dependency decision: market settlement leaf imports the agreed #354 scoring foundation and the existing finite-sum lemma as required by actual elaboration. Keep the finite Brier worked example downstream of package 3 plus FinDist.Measure; reuse pure/uniform witnesses. Do not introduce a market-state carrier, quiver abstraction, parallel propriety predicate, new mechanism layer, or choice dependency for the core identities. Only add a Choice client if needed. This audit is source inspection, not proof compilation. The actual import visibility and signatures must be checked on the target revision with Lean.
