# Finite Markov laws on FinDist — rank 2 design checkpoint

Status: proposal only, pending agreement on [#464](https://github.com/matheconlib/matheconlib/issues/464) and consultation with Daniel Lyng under [#447](https://github.com/matheconlib/matheconlib/issues/447). This document is a draft implementation contract, not a checked formalization or an adaptation of Econlib proof code. AI-assisted.

## Shared interface

Reuse `MathEconLib.Probability.FinDist` (the existing real standard simplex), with `P : α → FinDist α` for a finite state type. No new carrier, transition matrix, or probability-distance API. The single-step operation is `finMixture μ P`; use the existing `finMixture_pmf` for coordinates. For heterogeneous kernels the same row shape works for persuasion. Keep a named step alias only if reviewers want it.

Proposed declarations (names and signatures are provisional, not Lean-checked):

| Declaration | Contract |
|---|---|
| `iterStep P k μ` | Ordinary function iteration of the mixture, with zero and successor laws |
| `IsStationary P μ` | `finMixture μ P = μ` |
| `isStationary_iff` | For every t, Σ_s μ(s) P(s,t) = μ(t) |
| `expect_step` | Expectation of g after one step equals μ-expectation of the row expectations of g |
| `exists_isStationary` | For every kernel on a nonempty finite state space, a stationary law exists |
| `IsStationary.eq_of_pos` | Strict positivity of every entry implies any two stationary laws coincide |
| `IsStationary.geometric_convergence` | Under the same positivity, for each stationary μ and initial d, there exist C > 0 and 0 ≤ ρ < 1 with every coordinate error bounded by C ρ^k |
| `isStationary_iff_invariant` | Proposed bridge to Mathlib measure-kernel invariance on a finite discrete measurable space; exact pinned API still to check |

The expectation identity follows by swapping finite sums. For a deterministic row kernel, the step is the law pushed forward by that deterministic map. Iteration preserves stationary laws by induction. Do not require a nonempty type for purely conditional identities if a law is already supplied.

## Proof route and decision points

1. Existence: use a continuous affine map from the real simplex to itself. Compare the available Schauder fixed-point API (verify actual import path and hypotheses) with a Cesàro proof. The latter uses averages of the first N iterates for N > 0, the telescoping residual (μ_N − μ_0)/N, compactness of the simplex, and continuity. Choose the route with fewer dependencies after elaboration; no new Brouwer development.
2. Strict positivity: for nonempty finite α choose ε > 0 below every transition entry and set δ = card(α) ε. Row normalization gives δ ≤ 1. Choose ε strictly below the minimum (e.g. half) to ensure 0 < δ < 1, eliminating division by zero. Write each row as δ times the uniform law plus (1−δ) times a residual probability law. The common part cancels for two initial laws. Triangle inequality and row normalization give L1 contraction by 1−δ; iterate, obtain uniqueness and coordinate convergence. For uniqueness, apply the one-step bound to two fixed points, rather than assuming convergence. Keep this elementary bound private unless a second consumer or Mathlib review warrants an exported API.
3. Measure bridge: validate the pinned Mathlib constructor for countable kernels, its measurable-space requirements, and the exact invariance signature. Establish the one-step measure identity (kernel composition equals the measure of the finite mixture) and injectivity of the finite-law-to-measure map on a discrete finite space, using singleton masses. Then stationarity and invariance follow in both directions. Defer the bridge if it would force a broader interface decision; do not promise an unverified signature.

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

For the primary client, construct actual `FinDist` rows, prove row normalization and positivity, verify stationary masses, and apply the general uniqueness and convergence theorems. The identity and flip cases must construct the corresponding rows and prove the counterexamples, not just pin theorem types. For the absorbing case, derive uniqueness directly from u'=u/2. Check k=0 and k=1 separately as iteration orientation regressions.

## Placement and verification

- Proposed core: `MathEconLib/Probability/FinDist/Markov.lean`, with convergence in a sibling module only if it helps review/import boundaries.
- Example: `MathEconLibExamples/Probability/EmploymentFlows.lean`; test: `MathEconLibTest/Probability/MarkovPublicImport.lean` with public signature pins. Core must not import examples or tests.
- Before marking any implementation ready: agree API and attribution on #464; verify pinned dependencies and duplicate search; regenerate imports with `bash scripts/update-imports.sh`; run `lake build`, `bash scripts/update-imports.sh --check`, and `python3 scripts/check-proof-integrity.py`. Record exact commit and CI status, including axiom audit and warning delta. No placeholders or additional axioms. Compare informal statement and formal result independently.
- This documentation-only checkpoint does not change public declarations, imports, or Lean source. No compilation or proof-integrity result is claimed for this checkpoint.

## Source mapping and credit

Consult Daniel Lyng before substantial adaptation. Retain exact upstream notices and author credit in adapted files, with source commit, declarations, and changes to hypotheses/representation.

Pinned Econlib revision [d7bd9477476cade1c6695c8891746048ceddc52f](https://github.com/danlyng/Econlib/tree/d7bd9477476cade1c6695c8891746048ceddc52f) (Apache-2.0):
- [Basic.lean](https://github.com/danlyng/Econlib/blob/d7bd9477476cade1c6695c8891746048ceddc52f/Econlib/Probability/Markov/Basic.lean): `FiniteMarkovChain.step`, `nStep`, `IsStationary`, `isStationary_iff`.
- [Ergodic.lean](https://github.com/danlyng/Econlib/blob/d7bd9477476cade1c6695c8891746048ceddc52f/Econlib/Probability/Markov/Ergodic.lean): `exists_stationary`, `unique_stationary`, `geometric_convergence_to`.
- [Doeblin.lean](https://github.com/danlyng/Econlib/blob/d7bd9477476cade1c6695c8891746048ceddc52f/Econlib/Math/Probability/Doeblin.lean): contraction behind ergodic results.

References identified in #464 and intake notes; this document does not certify source proof bodies or their transitive axioms. Background: S. P. Meyn and R. L. Tweedie (1993), *Markov Chains and Stochastic Stability*, Springer. Related measure-level work in LeanEconomics and StatLean is not being ported. Coordinate with #184/#189, #459, #254 and Arthur's persuasion design. No stochastic Bellman optimality, general irreducibility/aperiodicity, continuous-state dynamics or new research claim.
