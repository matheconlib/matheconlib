# Package 1 — Positive affine invariance of scoring rules

Draft for upstream [#397, package 1](https://github.com/matheconlib/matheconlib/issues/397), requested by [Bo in #483](https://github.com/matheconlib/matheconlib/issues/483#issuecomment-7471590190). Depends on the agreed [#354](https://github.com/matheconlib/matheconlib/issues/354) foundation. This is a mathematical theorem draft, not an implemented Lean API.

## Exact contract

Let Ω be a measurable outcome space, D a class of probability measures on Ω, and S : D → Ω → ℝ a scoring rule. Assume all score sections S(q, ·) are integrable under every p ∈ D. Let a : ℝ and b : Ω → ℝ, with b integrable under every p ∈ D. Define T(q,y)=a S(q,y)+b(y). Write E_S(p,q) for expected score, G_S(p)=E_S(p,p), and R_S(p,q)=G_S(p)−E_S(p,q).

1. T has integrable score sections (for any real a).
2. E_T(p,q)=a E_S(p,q)+∫ b d p.
3. G_T(p)=a G_S(p)+∫ b d p, and R_T(p,q)=a R_S(p,q).
4. For a>0, every pairwise weak and strict expected-score comparison at fixed p is preserved and reflected. Consequently T is proper iff S is proper, and T is strictly proper iff S is strictly proper, under the stated integrability hypotheses. The forward implications are the required roadmap results; reflection and regret scaling are immediate companions, subject to maintainer preference.
5. If a>0, maximizing sets agree on any feasible subset of D, including empty sets and ties. This is an optional client; no attainment assumption or Choice import is needed for the core.

Proof: integrability follows from closure under constant scalar multiplication and addition. Integral linearity gives (2); specialize to q=p for G and subtract to cancel the offset for R. For fixed p, the offset has exactly the same expected value in every comparison, and multiplying by a positive real preserves and reflects weak and strict inequalities. Apply the #354 propriety characterizations. If reflection without assuming the original all-pairs guard is wanted, derive it from integrability of T and b using S(q,y)=a⁻¹(T(q,y)−b(y)); not necessary for the first PR.

## Market-scoring client (#483)

For any fixed incumbent R : D, set a=1 and b(y)=−S(R,y). All-pairs integrability of S implies the offset guard under every p. The transformed score is the incremental settlement S(q,y)−S(R,y), is proper/strictly proper whenever S is, has truthful expected reward R_S(p,R), and retains regret R_S(p,q). Thus package 38's single-trade incentive result is an application of package 1, with no duplicate propriety proof. The incumbent must be held fixed as the candidate report changes; this is not a dynamic equilibrium guarantee.

## Boundary checks and nonlinear counterexample

- a=1, b=0: identity; a=1 and any integrable offset: regret unchanged.
- a=0: reports all tie; strict propriety fails on a domain with at least two distinct reports. a<0 reverses strict comparisons, so a strictly proper rule on a nontrivial domain becomes improper. A singleton domain makes strictness vacuous.
- Outcome-only b is essential: for a strictly proper binary score, adding a report-dependent constant sufficiently favoring a false report can destroy propriety.
- Integrability of b is not optional on general measurable spaces. For example on (0,1] with uniform law, the zero score is integrable while b(y)=1/y is not; the real totalized integral cannot establish an admissible comparison.
- Nonlinear strictly increasing transforms need not preserve propriety, even with bounded scores and finite outcomes. On binary outcomes y∈{0,1}, take S(q,y)=1−2(q−y)² for probabilities q∈[0,1]. For true probability p, the expected regret is 2(p−q)² (expand the two terms), so this score is strictly proper. Let T=S³; x↦x³ is strictly increasing on ℝ. For p=3/4 compare q=7/8:

| report | S(q,1) | S(q,0) | E_S(p,q) | E_T(p,q) |
| --- | ---: | ---: | ---: | ---: |
| 3/4 (truth) | 7/8 | −1/8 | 5/8 | 257/512 |
| 7/8 | 31/32 | −17/32 | 19/32 | 21115/32768 |

The transformed expected score rises by 4667/32768>0 under misreporting, while the original expected score falls by 1/32. This is a counterexample to preservation under nonlinear increasing transformations, not a characterization of all such transforms. For a checked first client, the domain can be just the two laws with p=3/4 and q=7/8; verify both strict comparisons directly by finite expectations rather than require package 3 first. Do not export a duplicate Brier definition: a private example score suffices; package 3 owns the reusable Brier API.

## Implementation sketch, not elaborated

Use the proposed `ScoringRule D`, `HasIntegrableScores`, `IsProper`, `IsStrictlyProper`, `expectedScore`, `truthfulScore`, and `regret` from #354 once available. Suggested leaf names are provisional: `affine`, `hasIntegrableScores_affine`, `expectedScore_affine`, `truthfulScore_affine`, `regret_affine`, `IsProper.affine`, `IsStrictlyProper.affine`. Align with merged namespace, binder names and style before writing proofs. The integrability and linearity statements should not require positivity, which belongs only in the order lemmas.

- Use Mathlib closure of Integrable under multiplication by constants and addition, `MeasureTheory.integral_add` and `MeasureTheory.integral_const_mul` from [pinned Bochner.Basic](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean). These integral names were source-checked, not elaborated.
- Reuse #354 propriety and strictness accessors and `IsMaxOn`; for an optional choice client use [ChoiceFunction.ofValue](https://github.com/matheconlib/matheconlib/blob/6795adb2db3a7ee7295d4c6481c13b06a95d4527/MathEconLib/Choice/Value.lean), no new optimizer.
- Use [FinDist.Measure](https://github.com/matheconlib/matheconlib/blob/6795adb2db3a7ee7295d4c6481c13b06a95d4527/MathEconLib/Probability/FinDist/Measure.lean) for the finite application: `integrable_toMeasure`, `expect_eq_integral`, `toMeasure_eq_equivStdSimplex_symm`. No new probability carrier or foundational import. Use a private two-law example if the reusable Brier package is not ready.
- Target a small leaf after #354; keep #483 a downstream application. Pin literal all-pairs guards, reward sign, regret scaling, and the transformed strict comparison. Check named theorem applications, imports, `lake build`, proof integrity and CI at the actual target revision. No Lean/Lake available in the current environment; do not claim formal verification.

## Reproducible arithmetic check

The following Python standard-library command was run locally (Python 3.13.5): 2,187 exact affine identity cases and the nonlinear counterexample passed. This is finite-grid arithmetic evidence, not a proof of measure-theoretic integrability or Lean verification.

```python
from fractions import Fraction as F
from itertools import product

S = lambda q, y: 1 - 2 * (q - y)**2
E = lambda p, f: p*f(1) + (1-p)*f(0)
p, q = F(3,4), F(7,8)
assert E(p, lambda y: S(q,y)**3) > E(p, lambda y: S(p,y)**3)
grid = [F(i,8) for i in range(9)]
count = 0
for p,q,a,(b0,b1) in product(grid,grid,[F(1,3),F(1),F(7,2)],
                             product([F(-2),F(0),F(3)],repeat=2)):
    b = (b0,b1)
    T = lambda r,y: a*S(r,y)+b[y]
    assert E(p,lambda y:T(q,y)) == a*E(p,lambda y:S(q,y))+E(p,lambda y:b[y])
    assert E(p,lambda y:T(p,y)-T(q,y)) == a*2*(p-q)**2
    count += 1
assert count == 2187
```

Source: Tilmann Gneiting and Adrian E. Raftery (2007), *Strictly Proper Scoring Rules, Prediction, and Estimation*, [DOI](https://doi.org/10.1198/016214506000001437), cited by roadmap #397. The proof and concrete counterexample here are direct algebraic derivations; no claim of novel research or ported Lean proof.

## Second-pass verification and acceptance criteria (2026-12-07)

The executable companion [test_scoring_rule_affine.py](test_scoring_rule_affine.py) strengthens the original arithmetic smoke check. From the repository root, run:

```sh
python3 -m unittest discover -s docs -p test_scoring_rule_affine.py -v
```

All five tests passed locally under Python 3.13.5 (0.230 s for this run). Git blob `ac639078ae254140b73676caf9a7f0a435fc3b42` matches the committed file exactly. Coverage:

- 3,645 binary affine expectation/regret identities, including zero and negative scales, nine offset pairs, and both endpoint beliefs.
- 648 positive affine transformations of arbitrary two-report/two-outcome score tables (81 tables × 2 scales × 4 offsets), with both weak and strict comparisons checked in both directions, including proper, improper and tied rules. This avoids testing only a known proper Brier score.
- 125 belief/incumbent/report combinations checking the market-offset specialization, including no-change settlements and exact misreport regret.
- The exact nonlinear counterexample, including the transformed expected-score difference 4667/32768 and both original truthfulness comparisons on the two-law domain.
- Explicit zero and negative scale boundaries, and an offset depending on the report that destroys propriety.

These are finite arithmetic regression tests, not evidence of Lean elaboration, general measurable-space integrability, or proof integrity.

### Refined theorem boundaries

If the offset b is integrable under each admissible belief and a ≠ 0, all-pairs integrability is actually equivalent for S and T: the forward direction uses closure under addition and multiplication by a; the reverse uses S(q,y)=a⁻¹(T(q,y)−b(y)). Thus, if the merged propriety predicates include integrability, a positive-affine iff can be stated with only the offset guard by deriving the missing score guard in each direction. This is an optional strengthening; the requested preservation theorems take priority and must follow the merged #354 signatures. At a=0 reflection fails in general, including on a domain with two reports and an improper original score.

A first checked Lean application should prove the hypotheses for two distinct admissible binary laws, use the named affine theorem with a positive scale and a nonconstant outcome offset, and derive strict propriety and a concrete nonzero regret scaling. Then separately prove the cubed-score violation for the same private example. The market specialization can consume the same theorem without importing the example. Do not make package 1 depend on package 3.

### Status

Upstream #354 remains open and the inspected upstream tree has no ScoringRule directory; #495 has no new maintainer comments at the time of this check. Lean, Lake and Elan are not installed in the local environment. No competing foundation or unverified public Lean implementation is introduced. The remaining gates are actual #354 API agreement, Lean elaboration against the merged interface, repository import/proof-integrity checks and upstream review. The next code contribution should use that agreed foundation rather than another reference-model abstraction.
