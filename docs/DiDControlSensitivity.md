# What identifies a difference-in-differences effect?

There are two ways to use this guide. To compare **identifying assumptions** on
the same data, start with the [two-model example](DiDChangesInChanges.md).
To compare **control groups** under one assumption, start with the counties below.

## When two eligible controls disagree

**Which effects could explain all the comparisons at once?** Hold the treated cohort,
baseline, follow-up and outcome fixed. The same unobserved untreated change for the
target must work against every proposed control. This fact makes the *joint* restrictions
testable at the population level even though the target counterfactual is unobserved.

This follow-up to [MathEconLib #598](https://github.com/matheconlib/matheconlib/pull/598)
uses its existing `Window`, `Panel`, `change_eq` and sampling bounds.
The application example uses the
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

**The minimum feasible tolerance measures disagreement.** Selecting it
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

For the [econometrics roadmap](https://github.com/matheconlib/matheconlib/issues/914),
the sampling module can change independently of identification. Fix the target,
dates and control list. Let $d_c$ be the population contrasts and let each estimate
$X_c$ have a possibly data-dependent radius $r_c$. The following two failures are
the **same event**.

1. For some choice of control-specific drift tolerances, the sample band with
   radii $δ_c + r_c$ misses at least one feasible population effect.
2. At least one comparison has $|X_c-d_c| > r_c$.

The triangle inequality gives the coverage implication. For the converse, if
comparison $c$ fails, choose $θ=d_c$ and $δ_j=|d_j-d_c|$ for every $j$. This
nonnegative budget makes $θ$ feasible and the sample constraint at $c$ excludes it.
The converse uses the freedom to vary each budget separately. For common budgets
the coverage implication still applies. This is coverage of the entire identified
set. Coverage of one attainable value alone would be a different guarantee.

The [independent-cluster application](../MathEconLibExamples/Econometrics/StaggeredDiD/SensitivityClusters.lean)
uses a finite product law across clusters. Each cluster can contain dependent
observations and can contribute to every comparison. For contrast $c$, assume
deterministic weights $w_{ck}$, cluster scores in known intervals $[L_{ck},U_{ck}]$
almost surely and weighted score expectations equal to $d_c$. Then
$v_c=\sum_k w_{ck}^2(U_{ck}-L_{ck})^2/4$ is a valid variance proxy. This is one
way of supplying the joint error bound. A cluster bootstrap or a variance estimator
would require its own validity proof.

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

## Changing the target or the model

The [identification module](../MathEconLibExamples/Econometrics/StaggeredDiD/SensitivityIdentification.lean)
uses [Tetsuya Kaji's attainable-target interface](https://github.com/matheconlib/matheconlib/pull/1024)
and [Bo Cowgill's potential responses](https://github.com/matheconlib/matheconlib/pull/1053).
For each candidate schedule, `observedSchedule` selects each unit's realized
regime at every date. Matching the full recorded panel is distinct from imposing
timing and drift restrictions. With at least one control and exact parallel
trends, point identification holds exactly when all comparisons agree.
If the target is both the ATT and the treated group's untreated follow-up mean,
one schedule must realize both. Their joint set is
$\{(θ,\bar Y_{gt}-θ):θ\in\Theta(δ)\}$. Taking a product of marginal intervals
would generally include impossible pairs.

### A common example with changes-in-changes

In [Kaji's unequal-growth example](https://github.com/matheconlib/matheconlib/blob/8bd7dbcc44b2f7eeee2906cb60f2c211fa8876eb/MathEconLibExamples/Econometrics/ChangesInChanges.lean#L284-L337),
controls start with equal mass at 0 and 1. The untreated transition sends those values
to 1 and 3. Three quarters of treated units start at 1, where growth is larger.
Applying the transition to their own baseline distribution predicts a mean of
$5/2$. Applying the controls' average growth to the treated baseline predicts $9/4$.

Suppose the changes-in-changes model must also satisfy a bound on the gap in
mean growth. What is the smallest allowance consistent with the three observed
laws? The answer is **one quarter**, including equality. The unique law remains
attainable at and above that threshold. Below it, the combined model is empty.
The result holds for the effect at any fixed treated post mean, since subtracting
both predictions from the same number preserves their distance.

The [projection theorem](../MathEconLibExamples/Econometrics/StaggeredDiD/SensitivityProjection.lean)
also works when a law is only partially identified. Keep exactly those attainable
laws whose means satisfy every control's restriction. This requires checking
integrability for means. It does not imply that the same mean identifies the law.
The [runnable Lean comparison](DiDChangesInChanges.md#run-the-comparison)
uses #1216 separately. The DiD modules build independently of that draft.
The [roadmap discussion](https://github.com/matheconlib/matheconlib/issues/914#issuecomment-8102388182)
includes a shorter check of the threshold.

### Multiple dispatch for nonnested assumptions

Hold the observed distributions and the target fixed. Change the model the
researcher is willing to defend. The [Lean interface](../MathEconLibExamples/Econometrics/StaggeredDiD/SensitivityDispatch.lean)
uses the call `identify rule query data`. Lean uses the types
of the rule and the query to select the maps passed to `identifiedSet` at
elaboration time. The researcher chooses the assumptions. Lean checks which
values a compatible model can deliver. An empty set records an incompatible model.

* A mean parallel-trends model specifies the missing mean. It leaves the distribution
  otherwise unrestricted. Monotone changes-in-changes instead uses common outcome
  functions and stable latent distributions within groups. These are **nonnested**
  ways to complete the same data.
* A `DiDModel` supplies admissible worlds and observations. A query for the
  counterfactual distribution can use this interface without any mean.
  A `MeanModel` additionally supplies an untreated mean. For a model of laws,
  impose the necessary first-moment condition in this specialization.
* `identify rule Effect.att data` and `identify rule Joint.attMean data` read
  the treated follow-up mean from `data` via `TreatedMean.post`. A second
  scalar cannot be supplied. A three-cell changes-in-changes record omits
  treated follow-up, so the example labels a proposed fourth mean as a
  hypothetical scenario. It cannot be queried as an observed ATT.
* Increasing a trend bound simply relaxes a restriction on the same worlds. Exact
  parallel trends is the zero-bound case. Neither change needs another dispatch rule.

For a hypothetical observed treated follow-up mean of $19/8$, the example above gives

| Assumptions | Untreated mean | ATT |
|---|---:|---:|
| Parallel trends in means | $9/4$ | $+1/8$ |
| Monotone changes-in-changes | $5/2$ | $-1/8$ |

The models give strictly opposite signs exactly when the treated follow-up
mean lies strictly between $9/4$ and $5/2$. If the researcher maintains that
**one of these two models governs the whole population**, the sharp ATT set at
$19/8$ is $\{-1/8,+1/8\}$. Its sign is undetermined, yet zero is impossible.
Filling in the interval would add predictions neither model supports. A population
mixing the two mechanisms would require a separate model.

Requiring **both** restrictions is another question. In this example exact mean
parallel trends contradicts the changes-in-changes law. The $1/4$ sensitivity
threshold above is the minimum relaxation that makes the joint restrictions feasible.
The numerical example is illustrative population arithmetic and carries no claim of
statistical significance for the county data.

### What weighting controls can and cannot buy

For a fixed comparison window, impose separate bounds on every donor. For any
convex weights $w$, the weighted contrast then differs from the effect by at most
$\sum_c w_cδ_c$. Conversely, point masses recover every individual restriction.
Checking every convex mix therefore adds no information under these assumptions.
On the joint sampling event, the same bound with $δ_c+r_c$ holds even for
sample-selected weights on that list. The
[weights module](../MathEconLibExamples/Econometrics/StaggeredDiD/SensitivityWeights.lean)
does not justify restricting only the fitted mix or learning time weights. Those
are separate questions for synthetic DiD.

## Lean entry points

```lean
import MathEconLibExamples.Econometrics.DiDSensitivity
import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityClusters
import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityDispatch
import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityWeights
open MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity
#check identify
#check identify_trend_att
#check identify_alternative
#check identify_joint_eq
#check Design.identifiedSet_eq
#check Design.compatible_iff
#check Design.common_compatible_iff
#check Design.boundedSet_eq
#check Design.identifiedSet_public_eq
#check Design.joint_identifiedSet_public_eq
#check Design.isPointIdentified_zero_iff
#check identifiedSet_with_trend_bounds
#check simultaneous_band_failure_event_eq
#check Design.public_failure_le_of_joint
#check Design.public_failure_le_of_bounded_clusters
#check mem_band_iff_all_weights
#check weighted_error_le
#check Design.simultaneous_failure_le
```

* [Panel and completion](../MathEconLibExamples/Econometrics/StaggeredDiD/SensitivityPanel.lean)
* [Sharpness and compatibility](../MathEconLibExamples/Econometrics/StaggeredDiD/SensitivitySharp.lean)
* [Reusable interval geometry](../MathEconLibExamples/Econometrics/StaggeredDiD/SensitivityBand.lean)
* [Sampling guarantees](../MathEconLibExamples/Econometrics/StaggeredDiD/SensitivityInference.lean)
* [Client tests using the six observed totals](../MathEconLibTest/Econometrics/DiDSensitivity.lean)

Run `lake build MathEconLibTest.Econometrics.DiDSensitivity` from the repository.
The tests cover the conditional arithmetic and generic dispatch results.
The [optional draft client](DiDChangesInChanges.md) checks the two structural models.

### Reconstructing the county inputs

Use the [pinned panel](https://github.com/bcallaway11/did/blob/9ead26b9d37c7f2bc202bebc4f5e8220ab7e8c13/data/mpdta.rda)
and group counties by `first.treat`. The value 0 denotes never treated in this
panel. Round each county-year's `lemp` times $10^9$ to an integer before summing.
For each row, subtract the 2004 total from the 2006 total and divide by the
county count times $10^9$.

| First treatment | Counties | 2004 total | 2006 total |
|---|---:|---:|---:|
| 2006 | 40 | 260715348653 | 262297382982 |
| 0 | 309 | 1727927999427 | 1742418951152 |
| 2007 | 131 | 761212589718 | 762926498297 |

The Lean test takes these six totals and three counts as inputs. Extracting the
source data and verifying the treatment calendar are separate checks.

## Relation to the literature

The calendar follows the group-time comparisons of
[Callaway and Sant’Anna (2021)](https://doi.org/10.1016/j.jeconom.2020.12.001).
[Rambachan and Roth (2023)](https://doi.org/10.1093/restud/rdad018) develop robust
inference relating post-treatment deviations to pre-treatment trends. Here the researcher
specifies absolute long-difference restrictions across several control groups for one
target. This is a narrower exercise with a constructive sharpness proof and a conservative
simultaneous sampling bound. No claim of mathematical priority or replication of the
published paper's estimates is made.

Victor H. Aguiar proposed the sensitivity extension and using multiple dispatch
for nonnested DiD models. Tetsuya Kaji supplied the attainable-set framework and
the changes-in-changes example. AI assistance was used to develop the multi-control
construction, write the proofs, implement the illustration and check the results.
