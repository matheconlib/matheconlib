# Linear demand with bounded exclusion violations

This note accompanies
[`MathEconLibExamples/Econometrics/BoundedExclusion.lean`](../MathEconLibExamples/Econometrics/BoundedExclusion.lean),
the first econometrics example requested in
[#311](https://github.com/matheconlib/matheconlib/issues/311).

## Setting

A finite law over market states carries a binary cost shifter `Z`, a price `P`,
and a quantity `Q`. Both instrument values have positive probability, so the
group means `E[X ∣ Z = z]` are conditional expectations computed with the
existing `FinDist.conditionalOn` and `FinDist.expect`. Write
`Δ X = E[X ∣ Z = 1] − E[X ∣ Z = 0]`.

The structural demand equation is `Q = α + β P + U`. The bounded exclusion
restriction is `|Δ U| ≤ δ`; `δ = 0` is the exact mean exclusion restriction.

## What is proved

| Statement | Lean name |
| --- | --- |
| `Δ U = Δ Q − β Δ P` for every linear structure | `contrast_residual` |
| `β` is identified iff `\|Δ Q − β Δ P\| ≤ δ` (no first-stage condition) | `mem_identifiedSlopes_iff` |
| With `Δ P ≠ 0`, the sharp identified set is `[Δ Q/Δ P − δ/\|Δ P\|, Δ Q/Δ P + δ/\|Δ P\|]` | `identifiedSlopes_eq_Icc` |
| With `Δ P > 0`, the set is `[(Δ Q − δ)/Δ P, (Δ Q + δ)/Δ P]` | `identifiedSlopes_eq_Icc_of_firstStage_pos` |
| Exact exclusion point-identifies the Wald ratio | `identifiedSlopes_zero`, `slope_eq_waldRatio` |
| The smallest bound admitting `β = 0` is `\|Δ Q\|`, whatever the first stage | `isLeast_zero_mem_identifiedSlopes` |
| The minimum bound admitting any proposed slope `b` is `\|Δ Q − b Δ P\|` | `isLeast_mem_identifiedSlopes` |
| All compatible slopes are strictly below (above) a cutoff iff the upper (lower) endpoint is | `identifiedSlopes_subset_Iio_iff`, `identifiedSlopes_subset_Ioi_iff` |
| Without a first stage, the set is all of `ℝ` or empty | `identifiedSlopes_eq_univ_of_firstStage_eq_zero`, `identifiedSlopes_eq_empty_of_firstStage_eq_zero` |
| `\|Δ U\| ≤ δ` iff `U = γ Z + ε` with `\|γ\| ≤ δ` and `Δ ε = 0` | `meanExclusionWithin_iff_exists_directEffect` |
| With `Δ P ≠ 0`, the set is `{(Δ Q − γ)/Δ P : \|γ\| ≤ δ}` | `mem_identifiedSlopes_iff_exists_directEffect` |
| Under an empirical law, group means are sample group averages | `empirical_groupMean` |

Sharpness is part of the statement: `identifiedSlopes` is defined as the set of
slopes for which some intercept and residual reproduce the data and satisfy the
bound, and the theorem shows that this set equals the interval. Because the
residual is pinned down state by state once `α` and `β` are fixed, enlarging the
state space cannot admit further slopes.

The direct-effect form is the binary-instrument case of the support restriction
`γ ∈ [−δ, δ]` in Conley, Hansen, and Rossi (2012), *Plausibly Exogenous*,
[DOI: 10.1162/REST_a_00139](https://doi.org/10.1162/REST_a_00139).

## Checked finite example

`BoundedExclusionExamples.sample` is a four-observation sample with prices
`1, 3 | 2, 4` and quantities `5, 1 | 2, 0` at `Z = 0 | 1`, so `Δ P = 1` and
`Δ Q = −2`. Applying `identifiedSlopes_eq_Icc` gives

| Bound `δ` | Identified set | Lean name |
| --- | --- | --- |
| 0 | `{−2}` | `sample_identifiedSlopes_zero` |
| 1 | `[−3, −1]` | `sample_identifiedSlopes_one` |
| 2 | `[−4, 0]`, which admits zero | `sample_identifiedSlopes_two`, `zero_mem_sample_identifiedSlopes_two` |

`zero_notMem_sample_identifiedSlopes_one` shows that a bound of 1 still signs
the slope, and `sample_breakdown` shows that 2 is the smallest bound admitting a
zero slope. The stronger theorem `sample_all_slopes_negative_iff` states
that **every** compatible slope is strictly negative exactly when `0 ≤ δ < 2`
(with nonnegativity supplied as a hypothesis). At the boundary the slope zero
is compatible; above it, positive slopes are compatible as well.

## Joint contrast uncertainty: division-free sensitivity

Suppose an externally supplied rectangle bounds the population contrasts:
`|Δ P − p̂| ≤ εP` and `|Δ Q − q̂| ≤ εQ`, with all three bounds
`εP, εQ, δ` nonnegative. Define the projected slope set by existence of
some pair of contrasts in that rectangle satisfying bounded exclusion.

`ContrastBox.mem_compatibleSlopes_iff` characterizes that set exactly:

```text
|q̂ − β p̂| ≤ δ + εQ + |β| εP.
```

Necessity follows from the triangle inequality. Sufficiency constructs
explicit contrast witnesses by allocating the centre residual across the
three available error budgets, including the zero-budget case.

- `compatibleSlopes_zero_radii` recovers the original population identified
  set, even at a zero first stage.
- `identifiedSlopes_subset_compatibleSlopes` gives deterministic containment
  whenever the population contrasts lie in the rectangle.
- `weakFirstStage_example` gives a disconnected set: with p̂ = 0, q̂ = −2,
  εP = 1 and εQ = δ = 0, the set is (−∞, −2] ∪ [2, ∞).
- `zero_mem_compatibleSlopes_iff` says that zero is admitted exactly when
  |q̂| ≤ δ + εQ, regardless of the first-stage uncertainty.

This is sharp relative to the rectangle, not necessarily to additional
restrictions on the population law. The rectangle must be supplied
externally; no sampling distribution, confidence level, or coverage
guarantee is proved. A weak first stage is handled without a Wald ratio
or dropping observations. The disconnected example shows why simply
inflating a Wald interval can be misleading.

Independent exact-rational regression checks compare the scalar criterion
with the extrema of the affine residual at the four rectangle corners.
They are numerical/algebraic cross-checks, not a verified implementation:

```sh
python3 -m unittest discover -s docs -p 'test_bounded_exclusion_*.py'
```

## Synthetic bootstrap

[`bounded_exclusion_bootstrap.py`](bounded_exclusion_bootstrap.py) is a
numerical illustration and is not checked by Lean. It simulates

```text
Z ~ Bernoulli(1/2),  v, e ~ N(0, 1) independent,  u = 0.5 v + 0.5 e,
P = 1 + Z + v,       Q = 3 − 2 P + u,
```

so the population first stage is 1, the reduced form is −2, price is
endogenous, and OLS is biased. It computes the plug-in endpoints and uses the
same accepted bootstrap resamples for all three bounds, redrawing any resample
that misses an instrument value or has an exactly zero first stage. The script
reports both rejection counts and stops after a finite attempt limit rather
than looping indefinitely. Near-zero but nonzero first stages are not discarded.
These are conditional numerical summaries, not weak-instrument-robust inference.
With the defaults (`n = 1000`, 2000 resamples, seed 311):

```text
first stage dP = 0.9679, reduced form dQ = -1.9042, Wald = -1.9674
OLS slope (biased by endogeneity) = -1.6102
rejected resamples: missing group = 0, zero first stage = 0
```

| `δ` | Lower | Upper | Bootstrap SD (lower) | Bootstrap SD (upper) |
| --- | --- | --- | --- | --- |
| 0 | −1.9674 | −1.9674 | 0.0421 | 0.0421 |
| 1 | −3.0006 | −0.9342 | 0.0997 | 0.0495 |
| 2 | −4.0338 | 0.0990 | 0.1641 | 0.1093 |

Reproduce with `python3 docs/bounded_exclusion_bootstrap.py`.
Run the numerical regression tests with
`python3 -m unittest discover -s docs -p 'test_bounded_exclusion_bootstrap.py'`.
These cover the issue's exact sample, reversed instrument labels, missing groups,
zero and near-zero first stages, deterministic resampling, and retry limits. Each resample's
endpoints are the identified-set formula applied to that resample's empirical
law; Lean proves that correspondence, not the sampling properties of the
bootstrap. The endpoint standard deviations differ because the half-width
`δ/|Δ P|` moves with the estimated first stage.

## Not covered

Heterogeneous treatment effects, covariates, non-binary instruments, and
inference (coverage of bootstrap or union-of-confidence-interval procedures)
are not formalized.
