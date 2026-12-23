# Finite Markov laws on FinDist — rank 2 design checkpoint

Status: implementation contract following [Bo's decision on #464](https://github.com/matheconlib/matheconlib/issues/464#issuecomment-7503308887). The Mathlib-only Cesàro route and finite stationarity equation are agreed; production scope and credit still need coordination with Daniel Lyng under [#447](https://github.com/matheconlib/matheconlib/issues/447). This document is a draft implementation contract, not a checked formalization or an adaptation of Econlib proof code. AI-assisted.

## Shared interface

Reuse `MathEconLib.Probability.FinDist` (the existing real standard simplex), with `P : α → FinDist α` for a finite state type. No new carrier, transition matrix, or probability-distance API. The single-step operation is `finMixture μ P`; use the existing `finMixture_pmf` for coordinates. For heterogeneous kernels the same row shape works for persuasion. In [#582](https://github.com/matheconlib/matheconlib/pull/582), `FinDist.Markov.step P μ` is definitionally `finMixture μ P`.

State stationarity directly as `finMixture μ P = μ`. The table records the intended declarations and their contracts.

| Declaration | Contract |
|---|---|
| `iterStep P k μ` | Ordinary function iteration of the mixture, with zero and successor laws |
| Coordinate stationarity | For every t, Σ_s μ(s) P(s,t) = μ(t) |
| Stationary existence | For every kernel on a nonempty finite state space, a stationary law exists |
| Stationary uniqueness | Strict positivity of every entry implies any two stationary laws coincide |
| Geometric convergence | Under the same positivity, for each stationary μ and initial d, there exist C > 0 and 0 ≤ ρ < 1 with every coordinate error bounded by C ρ^k |
| `FinDist.stationary_iff_invariant` | `finMixture μ P = μ ↔ (FinDist.toKernel P).Invariant μ.toMeasure` on finite spaces with measurable singletons. Merged in [#664](https://github.com/matheconlib/matheconlib/pull/664). |
| `FinDist.Markov.toMeasure_iterStep` | `(iterStep P n μ).toMeasure = (FinDist.toKernel P ^ n) ∘ₘ μ.toMeasure` on finite spaces with measurable singletons. The draft [#665](https://github.com/matheconlib/matheconlib/pull/665) awaits #582. [#654](https://github.com/matheconlib/matheconlib/issues/654) |
| `FinDist.Markov.toKernel_pow_apply` | `(FinDist.toKernel P ^ n) s = (iterStep P n (FinDist.pure s)).toMeasure` on finite spaces with measurable singletons and decidable equality. The draft is stacked on #665 and checks the signature through `import MathEconLib`. This lets block-mixing clients identify their finite block-row measures with the corresponding kernel-power rows. [Draft #757](https://github.com/matheconlib/matheconlib/pull/757) · [Block-mixing design #683](https://github.com/matheconlib/matheconlib/issues/683) |

Reuse the shared `FinDist.expect_finMixture` from #472 rather than exporting a duplicate expectation identity. For a deterministic row kernel, the step is the law pushed forward by that deterministic map. Iteration preserves stationary laws by induction. Do not require a nonempty type for purely conditional identities if a law is already supplied.

## Proof route and decision points

1. Existence: use the Mathlib-only Cesàro proof selected in #464. Bo reports both cross-pin jobs passed the dependency and theorem-axiom checks, and the Schauder pilot proves the same finite nonempty existence statement. Do not pursue a second fixed-point development. Use averages of the first N iterates for N > 0, the telescoping residual (μ_N − μ_0)/N, compactness of the simplex, and continuity. Coordinate production scope and credit with Daniel before importing the existence proof into the library.
2. Strict positivity: for nonempty finite α choose ε > 0 below every transition entry and set δ = card(α) ε. Row normalization gives δ ≤ 1. The common uniform mass δ gives a contraction factor of at most 1−δ by the common-floor corollary in #480. Apply the one-step bound to two fixed points for uniqueness and iterate it for coordinate convergence.
3. [#492](https://github.com/matheconlib/matheconlib/pull/492) supplies `toPMF_finMixture`. The merged kernel bridge supplies `toMeasure_finMixture` for kernel application and `toKernel_finMixture` for kernel composition. The finite stationarity equation is `finMixture μ P = μ`. Measure-level clients use `FinDist.stationary_iff_invariant` to transport that equation to Mathlib's `Kernel.Invariant`. The reverse implication recovers the probability masses by evaluating the measures on measurable singletons. [Kernel bridge #497](https://github.com/matheconlib/matheconlib/pull/497) · [Stationarity equivalence #664](https://github.com/matheconlib/matheconlib/pull/664)
4. Proof reuse and coordination: after #473 and #492 land, assess replacing the three finite identity/composition proofs using Mathlib's PMF laws while preserving `FinDist.Basic` and its import cost. Coordinate #450 with Arthur so its refresh reuses #472's `FinDist.expect_finMixture`; full-disclosure and signal reachability are follow-on clients, not new carriers.

### Sharp contraction follow-ups

The approved [#484 design](https://github.com/matheconlib/matheconlib/issues/484#issuecomment-7740336581) is implemented in [#935](https://github.com/matheconlib/matheconlib/pull/935). The largest row TV distance is the least nonnegative one-step L1 factor, with point masses witnessing sharpness. Land #935 first and then replay [#480's row-overlap and common-floor results](https://github.com/matheconlib/matheconlib/pull/480#issuecomment-7740340600), keeping Kirkby's attribution and the weighted row-error bound. Coordinate the separate Cesàro existence work and credit on #464.

| Follow-up | Dependency and use |
| --- | --- |
| [Rectangular composition](https://github.com/matheconlib/matheconlib/pull/1012) | After #935, bound the coefficient for consecutive kernels by the product of the factors. #476 can use this for consecutive finite signals. [Design #685](https://github.com/matheconlib/matheconlib/issues/685) |
| [Finite block mixing](https://github.com/matheconlib/matheconlib/pull/1013) | After #935 and #582, use `FinDist.Markov.blockRows` to certify a TV bound at every later horizon for a supplied stationary law. The measure-level formulation can use #757. [Design #683](https://github.com/matheconlib/matheconlib/issues/683) |
| [Shared TV bridge](https://github.com/matheconlib/matheconlib/pull/1014) | After #935 and #804, identify `FinDist.dobrushin` with the maximum of `FinDist.tv` over row pairs. The row-pair bound gives #480 a direct route to coefficient estimates. |
| [Fixed-input equality](https://github.com/matheconlib/matheconlib/issues/931) | Discuss the common maximizing-event criterion separately, with the shared TV layer available for its event API. |

## Economic client and regression oracles

Take rows and laws in the order employed (E), unemployed (U); separation s, job-finding f. The next unemployment share is
```
u' = s(1−u) + (1−f)u = s + (1−s−f)u.
```
For s+f>0, the only stationary unemployment share is s/(s+f), with error after k steps exactly (1−s−f)^k times the initial signed error. This is an elementary two-state calculation, not a general convergence proof. The primary example follows the already-posted #464 values; a second case from the rank-2 intake notes checks a different calibration.

| Case | s | f | Stationary unemployment | Diagnostic |
|---|---:|---:|---:|---|
| #464 employment | 1/10 | 2/5 | 1/5 | Positive entries; error multiplier 1/2 |
| Alternate calibration | 1/10 | 1/2 | 1/6 | Positive entries; error multiplier 2/5 |
| Identity | 0 | 0 | Every u in [0,1] | Distinct stationary point masses; no unconditional uniqueness |
| Flip | 1 | 1 | 1/2 | Unique stationary law; starting from E gives u=0 on even k, u=1 on odd k; no convergence |
| Absorbing E | 0 | 1/2 | 0 | Unique stationary law and convergence despite zero entry |

The shared employment example in #686 keeps the explicit stationary law with employment mass 4/5. Its kernel compatibility test applies the public equivalence in #664 to that finite witness. The regression in #1016 reuses those rows for the sharp coefficient and exact one-period employment gap. When the general existence theorem is available, also apply it to the employment rows and transport the resulting finite stationary witness to an invariant probability measure using `stationary_iff_invariant`. Verify the explicit stationary masses in the existing regression. [Shared example draft #686](https://github.com/matheconlib/matheconlib/pull/686) · [Contraction regression #1016](https://github.com/matheconlib/matheconlib/pull/1016) · [Existence plan #464](https://github.com/matheconlib/matheconlib/issues/464#issuecomment-7740342026)

The identity and flip cases should construct the corresponding rows and prove the counterexamples. For the absorbing case, derive uniqueness directly from u'=u/2. Check k=0 and k=1 separately as iteration orientation regressions.

## Placement and verification

- The finite iteration core lives in `MathEconLib/Probability/FinDist/Markov.lean`.
- The stationarity equivalence lives in `FinDist.Kernel`. Use the explicit employment law and the absorbing-state criterion to exercise the public theorem.
- Put the finite-horizon bridge in `FinDist.Markov.Kernel`, with imports pointing to `FinDist.Markov` and `FinDist.Kernel`. Pin the general theorem and its specializations at horizons zero and one. Refresh the bridge onto `main` after #582 lands. A client of both bridges can check invariance at every horizon and exercise the two-step flip as a counterexample to the single-higher-power converse. [Horizon design #654](https://github.com/matheconlib/matheconlib/issues/654)
- Example: `MathEconLibExamples/Probability/EmploymentFlows.lean`; test: `MathEconLibTest/Probability/MarkovPublicImport.lean` with public signature pins. Core must not import examples or tests.
- Before marking any implementation ready: agree API and attribution on #464; verify pinned dependencies and duplicate search; regenerate imports with `bash scripts/update-imports.sh`; run `lake build`, `bash scripts/update-imports.sh --check`, and `python3 scripts/check-proof-integrity.py`. Record exact commit and CI status, including axiom audit and warning delta. No placeholders or additional axioms. Compare informal statement and formal result independently.
- This documentation-only checkpoint does not change public declarations, imports, or Lean source. No compilation or proof-integrity result is claimed for this checkpoint.

## Source mapping and credit

Consult Daniel Lyng before substantial adaptation. Retain exact upstream notices and author credit in adapted files, with source commit, declarations, and changes to hypotheses/representation.

Pinned Econlib revision [d7bd9477476cade1c6695c8891746048ceddc52f](https://github.com/danlyng/Econlib/tree/d7bd9477476cade1c6695c8891746048ceddc52f) (Apache-2.0):
- [Basic.lean](https://github.com/danlyng/Econlib/blob/d7bd9477476cade1c6695c8891746048ceddc52f/Econlib/Probability/Markov/Basic.lean#L56-L104): `FiniteMarkovChain.step`, `nStep`, `IsStationary`, `isStationary_iff`.
- [Ergodic.lean](https://github.com/danlyng/Econlib/blob/d7bd9477476cade1c6695c8891746048ceddc52f/Econlib/Probability/Markov/Ergodic.lean#L68-L264): `exists_stationary`, `unique_stationary`, `geometric_convergence_to`.
- [Doeblin.lean](https://github.com/danlyng/Econlib/blob/d7bd9477476cade1c6695c8891746048ceddc52f/Econlib/Math/Probability/Doeblin.lean#L103-L190): contraction behind ergodic results.

References identified in #464 and intake notes; this document does not certify source proof bodies or their transitive axioms. Mathematical background: David A. Levin and Yuval Peres (2017), *Markov Chains and Mixing Times*, 2nd ed., with contributions by Elizabeth L. Wilmer, AMS ([DOI](https://doi.org/10.1090/MBK/107)), especially finite stationarity and total variation. For the contraction tradition, Stéphane Gaubert and Zheng Qu (2015), *Dobrushin’s ergodicity coefficient for Markov operators on cones* ([repository record](https://hub.hku.hk/handle/10722/219773)). Our common-mass argument gives a sufficient bound, not the optimal Dobrushin coefficient. Related measure-level work in LeanEconomics and StatLean is not being ported. Coordinate with #184/#189, #459, #254 and Arthur's persuasion design. No stochastic Bellman optimality, general irreducibility/aperiodicity, continuous-state dynamics or new research claim.


## Referee addendum — 6 December 2026

- The economic oracles are correct: primary unemployment 1/5 and multiplier 1/2, alternate 1/6 and multiplier 2/5. A negative multiplier describes alternating signed errors, not failure of convergence unless its magnitude is one.
- The source existence theorem is independent of positivity; source uniqueness and geometric coordinate convergence require every entry positive. The half-minimum construction deliberately trades a sharper bound for a simple strictly positive residual mass. The absorbing example guards against mistaking the sufficient condition for necessity.
- For the Cesàro proof, N>0 is essential; use finite convex combinations of actual laws (or prove the coordinate sum and nonnegativity directly). The residual is exactly the difference between the Nth and zeroth laws divided by N. The compact simplex and continuity of the step, not convergence of raw iterates, are the existence argument.
- Prior-art audit: verified the pinned source declarations and the target's measure interface; Mathlib invariance is already defined, so do not introduce a competing measure-level stationary predicate. The bridge remains a separate stacked leaf; the later #464 decision requires its public equivalence after #497 lands, without blocking the independent finite existence proof.
- Attribution remains a consultation request, not permission or co-authorship. [Daniel/Arthur coordination](https://github.com/matheconlib/matheconlib/issues/464#issuecomment-7466383173); no upstream proof code or new public API in this documentation PR.

## Coordination addendum — 10 December 2026

[Arthur's response](https://github.com/matheconlib/matheconlib/issues/464#issuecomment-7600629637) confirms compatibility with #450 and offers review of the API PR. Retain bare rows, use a transition-first `step P μ` with a definitional bridge to `finMixture μ P`, keep raw finite stationarity, and reuse `jointLaw` and `posterior` if a later client needs them. We choose the `FinDist.Markov` namespace to avoid collisions. #472, #473 and #492 have merged. #497 has [Bo's formal approval](https://github.com/matheconlib/matheconlib/pull/497#pullrequestreview-6260453295) but has not merged at inspection. The design amendment in #464 records retaining the direct finite proofs in Basic to avoid a new PMF import and an import cycle; do not duplicate that investigation.

The separate [finite-horizon API draft #582](https://github.com/matheconlib/matheconlib/pull/582) implements only the independently agreed step and ordinary-iteration identities, coordinate stationarity and fixed-iterate characterization, with public-import regressions for identity, flip and the alternate employment calibration. No general stationary existence, strict-positive uniqueness/convergence, or public measurable-invariance equivalence is included. Exact initial review head `2383de25e98cad47b021dc0ea3c12efb4ab275f7`; CI not yet verified. This supersedes earlier provisional wording about whether to include a step alias. Daniel's scope, credit and collaboration response remains outstanding; no consent inferred, no external proof code adapted, and this design PR stays documentation-only and draft. The implementation draft is an API review proposal, not a claim that all of #464 is approved or solved.
