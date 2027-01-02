# Finite Markov laws on FinDist

This draft records [the design agreed in #464](https://github.com/matheconlib/matheconlib/issues/464#issuecomment-7503308887) for rank 2 of #447. It proposes a Mathlib-only Cesàro proof of stationary existence. Coordinate scope and attribution with Daniel Lyng before adapting any external work. AI-assisted.

## Shared interface

Reuse `MathEconLib.Probability.FinDist` (the existing real standard simplex), with `P : α → FinDist α` for a finite state type. No new carrier, transition matrix, or probability-distance API. The single-step operation is `finMixture μ P`; use the existing `finMixture_pmf` for coordinates. For heterogeneous kernels the same row shape works for persuasion. The finite API in #582 uses `FinDist.Markov.step P μ`, definitionally equal to `finMixture μ P`.

Proposed declarations (names and signatures are provisional, not Lean-checked here). State stationarity directly as `finMixture μ P = μ`; do not introduce a named predicate or step alias unless reviewers request one:

| Declaration | Contract |
|---|---|
| `iterStep P k μ` | Ordinary function iteration of the mixture, with zero and successor laws |
| Coordinate stationarity | For every t, Σ_s μ(s) P(s,t) = μ(t) |
| Stationary existence | For every kernel on a nonempty finite state space, a stationary law exists |
| Stationary uniqueness | Strict positivity of every entry implies any two stationary laws coincide |
| Geometric convergence | Under the same positivity, for each stationary μ and initial d, there exist C > 0 and 0 ≤ ρ < 1 with every coordinate error bounded by C ρ^k |
| Stationarity/invariance equivalence | `finMixture μ P = μ ↔ (FinDist.toKernel P).Invariant μ.toMeasure` using the kernel bridge from #497 |

Reuse the shared `FinDist.expect_finMixture` from #472 rather than exporting a duplicate expectation identity. For a deterministic row kernel, the step is the law pushed forward by that deterministic map. Iteration preserves stationary laws by induction. Do not require a nonempty type for purely conditional identities if a law is already supplied.

## Proof route and decision points

1. Existence: use the Mathlib-only Cesàro proof selected in #464. Bo reports both cross-pin jobs passed the dependency and theorem-axiom checks, and the Schauder pilot proves the same finite nonempty existence statement. Do not pursue a second fixed-point development. Use averages of the first N iterates for N > 0, the telescoping residual (μ_N − μ_0)/N, compactness of the simplex, and continuity. Coordinate production scope and credit with Daniel before importing the existence proof into the library.
2. Strict positivity: for nonempty finite α choose ε > 0 below every transition entry and set δ = card(α) ε. Row normalization gives δ ≤ 1. Choose ε strictly below the minimum (e.g. half) to ensure 0 < δ < 1, eliminating division by zero. Write each row as δ times the uniform law plus (1−δ) times a residual probability law. The common part cancels for two initial laws. Triangle inequality and row normalization give L1 contraction by 1−δ; iterate, obtain uniqueness and coordinate convergence. For uniqueness, apply the one-step bound to two fixed points, rather than assuming convergence. Keep this elementary bound private unless a second consumer or Mathlib review warrants an exported API.
3. Measure bridge: [#492](https://github.com/matheconlib/matheconlib/pull/492) supplies `toPMF_finMixture` and [#497](https://github.com/matheconlib/matheconlib/pull/497) supplies the kernel bridge. Its `toKernel` uses `Kernel.ofFunOfCountable`; `toMeasure_finMixture` identifies the measure of the mixture with `toKernel P ∘ₘ μ.toMeasure`, and `toKernel_finMixture` preserves kernel composition. The test-local stationarity equivalence uses `FinDist.toPMF_injective` and `PMF.toMeasure_injective`. Expose the equivalence separately, with the finite state space carrying measurable singletons. Do not introduce a competing measure-level predicate.
4. Keep the direct finite proofs in `FinDist.Basic` to avoid a PMF import cycle. For contraction, #935 proposes the sharp one-step coefficient. The lower-envelope estimate and weighted row perturbation in #480 build on that result. Reuse these estimates for the convergence proof.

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

For the primary client, reuse the test-local employment regression in #497 (employment mass 4/5), then exercise the public existence theorem and invariance bridge together once available. Verify stationary masses and apply the general uniqueness and convergence theorems when those separately scoped results land. The identity and flip cases must construct the corresponding rows and prove the counterexamples, not just pin theorem types. For the absorbing case, derive uniqueness directly from u'=u/2. Check k=0 and k=1 separately as iteration orientation regressions.

## Placement and verification

- Proposed core: `MathEconLib/Probability/FinDist/Markov.lean`, with convergence in a sibling module only if it helps review/import boundaries.
- Example: `MathEconLibExamples/Probability/EmploymentFlows.lean`; test: `MathEconLibTest/Probability/MarkovPublicImport.lean` with public signature pins. Core must not import examples or tests.
- Before marking any implementation ready: agree API and attribution on #464; verify pinned dependencies and duplicate search; regenerate imports with `bash scripts/update-imports.sh`; run `lake build`, `bash scripts/update-imports.sh --check`, and `python3 scripts/check-proof-integrity.py`. Record exact commit and CI status, including axiom audit and warning delta. No placeholders or additional axioms. Compare informal statement and formal result independently.
- This documentation-only checkpoint does not change public declarations, imports, or Lean source. No compilation or proof-integrity result is claimed for this checkpoint.

## Source mapping and credit

Consult Daniel Lyng before substantial adaptation. Retain exact upstream notices and author credit in adapted files, with source commit, declarations, and changes to hypotheses/representation.

Pinned Econlib revision [d7bd9477476cade1c6695c8891746048ceddc52f](https://github.com/danlyng/Econlib/tree/d7bd9477476cade1c6695c8891746048ceddc52f) (Apache-2.0):
- [Basic.lean](https://github.com/danlyng/Econlib/blob/d7bd9477476cade1c6695c8891746048ceddc52f/Econlib/Probability/Markov/Basic.lean#L56-L104): `FiniteMarkovChain.step`, `nStep`, `IsStationary`, `isStationary_iff`.
- [Ergodic.lean](https://github.com/danlyng/Econlib/blob/d7bd9477476cade1c6695c8891746048ceddc52f/Econlib/Probability/Markov/Ergodic.lean#L68-L264): `exists_stationary`, `unique_stationary`, `geometric_convergence_to`.
- [Doeblin.lean](https://github.com/danlyng/Econlib/blob/d7bd9477476cade1c6695c8891746048ceddc52f/Econlib/Math/Probability/Doeblin.lean#L103-L190): contraction behind ergodic results.

References identified in #464 and intake notes; this document does not certify source proof bodies or their transitive axioms. Mathematical background: David A. Levin and Yuval Peres (2017), *Markov Chains and Mixing Times*, 2nd ed., with contributions by Elizabeth L. Wilmer, AMS ([DOI](https://doi.org/10.1090/MBK/107)), especially finite stationarity and total variation. For the contraction tradition, Stéphane Gaubert and Zheng Qu (2015), *Dobrushin’s ergodicity coefficient for Markov operators on cones* ([repository record](https://hub.hku.hk/handle/10722/219773)). A common floor gives a sufficient contraction bound. Pairwise row distances give the optimal coefficient. Related measure-level work in LeanEconomics and StatLean is not being ported. Coordinate with #184/#189, #459, #254 and Arthur's persuasion design. No stochastic Bellman optimality, general irreducibility/aperiodicity, continuous-state dynamics or new research claim.


## Referee addendum — 6 December 2026

- The economic oracles are correct: primary unemployment 1/5 and multiplier 1/2, alternate 1/6 and multiplier 2/5. A negative multiplier describes alternating signed errors, not failure of convergence unless its magnitude is one.
- The source existence theorem is independent of positivity; source uniqueness and geometric coordinate convergence require every entry positive. The half-minimum construction deliberately trades a sharper bound for a simple strictly positive residual mass. The absorbing example guards against mistaking the sufficient condition for necessity.
- For the Cesàro proof, N>0 is essential; use finite convex combinations of actual laws (or prove the coordinate sum and nonnegativity directly). The residual is exactly the difference between the Nth and zeroth laws divided by N. The compact simplex and continuity of the step, not convergence of raw iterates, are the existence argument.
- The measurable invariance equivalence can follow separately from finite existence. Use Mathlib’s existing `Kernel.Invariant`.
- Attribution remains a consultation request, not permission or co-authorship. [Daniel/Arthur coordination](https://github.com/matheconlib/matheconlib/issues/464#issuecomment-7466383173); no upstream proof code or new public API in this documentation PR.

## Related work

[Arthur's response](https://github.com/matheconlib/matheconlib/issues/464#issuecomment-7600629637) confirms compatibility with #450 and offers review of the API PR. Persuasion clients can reuse `jointLaw` and `posterior` with the same row representation.

The separate [finite-horizon API draft #582](https://github.com/matheconlib/matheconlib/pull/582) implements only the independently agreed step and ordinary-iteration identities, coordinate stationarity and fixed-iterate characterization, with public-import regressions for identity, flip and the alternate employment calibration. No general stationary existence, strict-positive uniqueness/convergence, or public measurable-invariance equivalence is included.
