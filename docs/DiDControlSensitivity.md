# When two eligible DiD controls disagree

**Which effects could explain all the comparisons at once?** Hold the treated cohort,
baseline, follow-up and outcome fixed. The same unobserved untreated change for the
target must work against every proposed control. This fact makes the *joint* restrictions
testable at the population level even though the target counterfactual is unobserved.

This local follow-up to [MathEconLib #598](https://github.com/matheconlib/matheconlib/pull/598)
uses its existing `Window`, `Panel`, `change_eq` and sampling bounds.
It leaves the parent contribution intact. The application example uses the
[Callaway–Sant’Anna teaching dataset](https://bcallaway11.github.io/did/reference/mpdta.html).

## A sign reversal in log teen employment

Consider the 40 counties in states first raising their minimum wage in 2006.
Compare equally weighted county means of log teen employment in 2004 and 2006.
Using the package's 2003–2007 observation window and assuming zero anticipation gives
two timing-eligible controls. No covariate adjustment or annualization is used.

| Group | Counties | Mean change | Target minus control |
|---|---:|---:|---:|
| 2006 adoption | 40 | +0.039551 | — |
| Never treated in the panel | 309 | +0.046896 | −0.007345 |
| 2007 adoption | 131 | +0.013083 | +0.026468 |

The sign also flips with 2003 or 2005 as the baseline under zero anticipation.
The 2004 baseline allows a comparison with a second design admitting one year
of anticipation while holding both dates fixed. The 2007 cohort can then be affected
in 2006 and is excluded. This restriction concerns when responses can start.
It does not establish parallel untreated trends for the remaining control.

Suppose each control's counterfactual trend gap is bounded by the same amount ρ over
the entire 2004–2006 interval. For these sample means the intersection is approximately

$$
[0.02646759-ρ,\;-0.00734543+ρ].
$$

* Below **0.01690651**, the two sample intervals have no common point, up to rounding.
* At the exact minimum the only compatible value is approximately **0.00956108**.
* Between the minimum and **0.02646759**, excluding the latter, every compatible value
  is positive. At the upper threshold zero enters.
* For illustration, ρ = 0.02 gives **[0.006468, 0.012655]**. With one year of
  anticipation the remaining interval is **[−0.027345, 0.012655]**. The dates and
  target are unchanged.

**The minimum feasible tolerance is a diagnostic, not a calibration.** Selecting it
because it gives a singleton forces a point estimate by construction. Control
agreement cannot rule out a common error relative to the treated group's true trend.
The empirical numbers above use sample means. A difference in sample controls alone
cannot reject a population model. Policy adoption is at the state level. A claim of
statistical significance would require a defensible sampling or assignment model
accounting for that dependence.

## What Lean proves

For the target group g, baseline b and follow-up t, let T be the group's observed mean
change and Cⱼ the observed mean change of control j. Each group has positive mass in a
common finite population. The target must satisfy b + a < g ≤ t for anticipation
allowance a. Each control is never treated or adopts strictly after t + a.
Assume consistency and no effects before the allowed anticipation window.

Write τ for the group-time ATT and U for the mean change that the target would have
experienced under never adopting. The comparison identity and sensitivity assumptions are

$$
d_j = T-C_j = τ+(U-C_j), \qquad |U-C_j|\leq δ_j .
$$

The sharp set of feasible effects and an equivalent compatibility test are

$$
\Theta(δ)=\bigcap_j[d_j-δ_j,d_j+δ_j],
\qquad
\Theta(δ)\ne\varnothing\ \Longleftrightarrow\ |C_j-C_k|\leq δ_j+δ_k\quad\text{for all }j,k .
$$

The test on the right assumes a finite nonempty list. The target change cancels. For
a common tolerance, the minimum is half the range of the controls' changes. The
smallest common tolerance admitting zero is the largest absolute observed contrast.
The formulas also work with one control, for which the minimum feasible tolerance
is always zero. With no controls the unrestricted set is the entire real line.

**Why sharpness matters.** The proof constructs a full potential-outcome schedule for
every candidate effect in the intersection, even if no initial latent fit is supplied.
It sets each target unit's never-adoption outcome at t to the observed target mean at
t minus the candidate effect. At this one date for these units the same value is
used for every other hypothetical adoption regime except their actual one. Everywhere
else the schedule copies the observations. This preserves the whole observed panel,
the unit weights and the cohort labels. The witness even satisfies the timing restriction
for hypothetical adoption dates. One schedule fits all controls simultaneously.

If every recorded and potential outcome lies in a known real interval [L,U₀], the
sharp set intersects the previous set with [Ȳgt−U₀, Ȳgt−L]. Here Ȳgt is the target's
observed follow-up mean. This result permits every real value in that support.
Binary outcomes, monotone response, or restrictions linking several targets can
require a different witness. Marginal sharpness for one target gives no automatic
joint result across targets.

## Sampling and interpretation

For a prespecified finite list of comparisons under a common sampling law, suppose
each centered estimation error is sub-Gaussian with fixed variance proxy vⱼ and choose
positive error allocations αⱼ below one in advance. Set
rⱼ = √(2vⱼ log(2/αⱼ)). The probability of missing any compatible effect at **any**
budget is bounded by the sum of the αⱼ when each sample interval is expanded by rⱼ.
The formal theorem bounds outer probability even for the existential failure event.
The same target observations can be reused across comparisons. No independence across
the estimators is required. The guarantee is simultaneous over sensitivity budgets
for this fixed list. It does not license searching over untreated baselines or targets
without also accounting for that search. No appropriate variance proxies were
established for the teaching sample.

## Lean entry points

```lean
import MathEconLibExamples.Econometrics.DiDSensitivity
open MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity
#check Design.identifiedSet_eq
#check Design.compatible_iff
#check Design.common_compatible_iff
#check Design.boundedSet_eq
#check Design.simultaneous_failure_le
```

* [Panel and completion](../MathEconLibExamples/Econometrics/StaggeredDiD/SensitivityPanel.lean)
* [Sharpness and compatibility](../MathEconLibExamples/Econometrics/StaggeredDiD/SensitivitySharp.lean)
* [Reusable interval geometry](../MathEconLibExamples/Econometrics/StaggeredDiD/SensitivityBand.lean)
* [Sampling guarantees](../MathEconLibExamples/Econometrics/StaggeredDiD/SensitivityInference.lean)
* [Client tests using the six observed totals](../MathEconLibTest/Econometrics/DiDSensitivity.lean)

Run `lake build MathEconLibTest.Econometrics.DiDSensitivity` from the repository.
The client checks the rational arithmetic for submitted totals, with each county-year
rounded to nine decimal places before summing. Raw data extraction and the Rust
program are separately checked steps outside Lean.

## Relation to the literature

The calendar follows the group-time comparisons of
[Callaway and Sant’Anna (2021)](https://doi.org/10.1016/j.jeconom.2020.12.001).
[Rambachan and Roth (2023)](https://doi.org/10.1093/restud/rdad018) develop robust
inference relating post-treatment deviations to pre-treatment trends. Here the researcher
specifies absolute long-difference restrictions across several control groups for one
target. This is a narrower exercise with a constructive sharpness proof and a conservative
simultaneous sampling bound. No claim of mathematical priority or replication of the
published paper's estimates is made.

Victor H. Aguiar's earlier design proposed a single-control sensitivity extension.
AI assistance was used to develop the multi-control construction, write the proofs,
implement the illustration and check the results.
