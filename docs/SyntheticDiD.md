# Synthetic difference in differences

**Can two researchers fit the same panel equally well and report opposite signs?**
Yes. In the [worked Lean example](../MathEconLibTest/Econometrics/SyntheticDiD.lean),
every estimate between −1 and +1 comes from a global minimum. A second
question is whether different control groups could support **one** causal
effect. Both questions reduce to finding two endpoints.

The [Lean entry point](../MathEconLibExamples/Econometrics/SyntheticDiD.lean)
covers a balanced panel with one common treatment date and a rectangular
treated block. For a staggered design, first define an eligible cohort and
window as in [DiD control sensitivity](DiDControlSensitivity.md). Combining
several cohort effects requires a separate choice of target and weights.

For outcomes observed as distributions, see [Quantile curves and a shared
untreated distribution](SyntheticDiDQuantiles.md). The finite-grid example
compares a shape restriction alone with the same restriction at a given mean.

~~~lean
import MathEconLibExamples.Econometrics.SyntheticDiD

open MathEconLib.Examples.Econometrics.SyntheticDiD

#check paperEstimates_eq_regressionEstimates
#check estimates_eq_timeLP
#check estimates_and_effects
#check all_time_weights_iff
#check mem_block_att_iff
#check identify_pool_att
#check finite_donor_pool_bounds
~~~

## Which module should I import?

Follow the [synthetic DiD plan on the econometrics roadmap](https://github.com/matheconlib/matheconlib/issues/914#issuecomment-8102388182)
by starting with donor weights and adding time fitting only if the design calls for it.
Each row below gives an import under `MathEconLibExamples.Econometrics.SyntheticDiD`.
The short import above exposes all of them.

| Research question | Module | What the researcher supplies |
|---|---|---|
| What does a given pair of weights estimate? | [Contrasts](../MathEconLibExamples/Econometrics/SyntheticDiD/Contrasts.lean) | A [panel](../MathEconLibExamples/Econometrics/SyntheticDiD/Basic.lean) and four weight vectors |
| Which estimates fit the donors at fixed pre dates and weights? | [Donors](../MathEconLibExamples/Econometrics/SyntheticDiD/Donors.lean) | A pre-period distribution and a donor penalty |
| What if we also fit the pre-period weights? | [Estimator](../MathEconLibExamples/Econometrics/SyntheticDiD/Estimator.lean) | A second penalty, possibly zero |
| How does the published estimator relate to regression? | [Paper](../MathEconLibExamples/Econometrics/SyntheticDiD/Paper.lean) | A common adoption block and enough pre dates for the tuning rule |
| Which observations are eligible? | [Adoption](../MathEconLibExamples/Econometrics/SyntheticDiD/Adoption.lean) | A cohort, calendar, comparison group and anticipation horizon |
| Which effects can the same observations support? | [BlockModel](../MathEconLibExamples/Econometrics/SyntheticDiD/BlockModel.lean) and [DonorPools](../MathEconLibExamples/Econometrics/SyntheticDiD/DonorPools.lean) | Restrictions on the untreated panel and a target |
| How does sampling error affect a fit chosen from the data? | [Sampling](../MathEconLibExamples/Econometrics/SyntheticDiD/Sampling.lean) | A simultaneous bound for the donor-by-date comparisons |

The [roadmap](https://github.com/matheconlib/matheconlib/issues/914) separates
attainable targets (EC1), potential outcomes (EC2), coverage (EC11) and estimator
inference (EC12). Sections 3 and 4 apply EC1 and EC2 through the
[shared DiD interfaces](https://github.com/matheconlib/matheconlib/pull/1327).
Section 6 transfers a supplied simultaneous bound in the spirit of EC11.
Its calibration under a particular sampling design remains separate.

For large donor pools, see the [closed form and boundary corrections](SyntheticDiDClosedForm.md).

## 1. Fit the estimator

The starting point is Arkhangelsky, Athey, Hirshberg, Imbens and Wager,
[Synthetic Difference in Differences](https://doi.org/10.1257/aer.20190159)
(2021). The equation numbers below follow the
[open version, Algorithm 1 and footnote 3](https://www.nber.org/system/files/working_papers/w25532/w25532.pdf#page=6).

Let $C,I,B,A$ index controls, treated units, dates before adoption and dates
after adoption, respectively, with the first treated date included in $A$.
Choose probability weights $\nu$ on $I$ and $\pi$ on $A$. Write
$\bar Y_{It}=\sum_i\nu_iY_{it}$ and $\bar Y_{cA}=\sum_a\pi_aY_{ca}$.
Each optimization has its own free intercept.

$$
\begin{aligned}
\min_{w\in\Delta_C,\ a\in\mathbb R}\quad&
 \sum_{t\in B}\left(a+\sum_c w_cY_{ct}-\bar Y_{It}\right)^2+r\|w\|^2,\\
\min_{\lambda\in\Delta_B,\ b\in\mathbb R}\quad&
 \sum_{c\in C}\left(b+\sum_t\lambda_t Y_{ct}-\bar Y_{cA}\right)^2+s\|\lambda\|^2.
\end{aligned}
$$

In the display the second inner sum runs over pre dates. The coefficient
in the weighted unit and time fixed-effects regression is

$$
D(w,\lambda,Y)=\sum_{a\in A}\pi_a g_a(w)-\sum_{t\in B}\lambda_t g_t(w),
\qquad g_t(w)=\bar Y_{It}-\sum_{c\in C}w_cY_{ct}.
$$

With each block normalized to mass one, a least-squares minimizer exists
and every minimizer has this coefficient. Zero weights are allowed.
Individual fixed effects can be nonunique. The proof projects onto the
space of weighted fitted values, then uses a residual perturbation to
identify the treatment coefficient.

At a fixed $\lambda$, `donorEstimates` fits only $w$ and the donor intercept.
`mem_estimates_iff_donor` takes the union of those answers over all optimal
$\lambda$. This preserves every tied fit. In the example below, fixing
$\lambda$ and using the paper's donor penalty gives the single answer
$\lambda_1-\lambda_2$. Fitting $\lambda$ can produce an entire interval.
Both stages reuse [Fit](../MathEconLibExamples/Econometrics/SyntheticDiD/Fit.lean).
`Profile.isFit_iff` treats the intercept as a free constant control. Its normal
equation says the residuals sum to zero. The remaining fit is an application of
[shared simplex least squares](../MathEconLib/Statistics/SimplexLeastSquares.lean)
to centered series. The same support test applies on both axes. A positive
ridge identifies weights, while at zero ridge the fitted series is still unique
and different optimal weights may give different later predictions.

`paperEstimates` uses uniform $\nu,\pi$, $s=0$, and
$r=|B|\sqrt{|I||A|}\,\widehat{\sigma}^2$. The variance pools all pre-treatment
first differences of controls around one grand mean and divides by
$|C|(|B|-1)$. This version requires at least two pre dates. The paper discusses
a tiny time penalty to break ties in practice. Use `estimates` with explicit
$r,s$ to represent that objective. The [R implementation](https://github.com/synth-inference/synthdid/blob/master/R/synthdid.R)
includes numerical choices of its own. These theorems describe exact optimization.

## 2. Diagnose a sign reversal

| Unit | Pre 1 | Pre 2 | Pre 3 | Post |
|---|---:|---:|---:|---:|
| Control 1 | 0 | 2 | 3 | 2 |
| Control 2 | 2 | 4 | 3 | 4 |
| Treated | 1 | 5 | 4 | 4 |

Both donors get weight one half for every $r\ge 0$. The fitted unit
intercept is 1. The paper's tuning gives $r=9/2$. At $s=0$ every
$\lambda=(p,1-p,0)$, with $0\le p\le1$, fits both post outcomes of controls
exactly with intercept $2p$. The treated-minus-synthetic gaps are $(0,2,1)$
before and $1$ after treatment. Thus $D=2p-1$. These are all the optima.
For this panel, any strictly positive time ridge forces the first two
weights to agree by symmetry and gives $D=0$. A tie-breaking rule can
select one number even when the data allow many equally good fits.

**A practical way to compute the full range.** With $r>0$ and $s=0$,
take one exact solution $(w,\lambda)$ and choose any anchor donor $c_0$.
Minimize and maximize the following linear objective over the same constraints.

$$
\sum_{t\in B}v_t\left(\sum_{a\in A}\pi_a g_a(w)-g_t(w)\right),
\quad v\in\Delta_B,\qquad
\sum_{t\in B}(v_t-\lambda_t)(Y_{ct}-Y_{c_0t})=0\quad(c\in C).
$$

Optimal fits share their fitted values. Taking differences eliminates the
free intercept, so these constraints describe *exactly* the optimal time
weights. `estimates_eq_timeLP` proves the equivalence. When both axes have
ties, `contrast_ties_add` eliminates the cross term. Relative to an anchor
fit, add the two one-axis estimates and subtract the anchor estimate once.
Two linear programs per unpenalized axis suffice. `estimates_eq_Icc` proves
that there are no gaps between the two endpoints for nonnegative penalties.

For a more conservative check, hold $w$ fixed and allow **all** simplex time
weights. `all_time_weights_iff` says it suffices to check each pre date
separately. This also diagnoses dependence on dates when the fit is unique.

## 3. Say what makes the target causal

**Calendar and potential outcomes (EC2).** `Adoption.Block` holds the
adoption cohort fixed across dates when evaluating `PotentialResponse.select`.
Consistency links that response to the observed outcome. Limited anticipation
is a separate condition on the cells used as untreated comparisons.
In the [constructed adoption test](../MathEconLibTest/Econometrics/SyntheticDiDAdoption.lean),
every choice of donor and pre-period weights recovers the effect 2.
Allowing one period of anticipation removes the 2007 cohort as a control in
2006 and removes 2005 as a clean pre date for the 2006 cohort.

Let $Y=Y^0+\mathbf 1_{I\times A}\tau$ with unrestricted real outcomes and
possibly heterogeneous effects. The target $\theta=\sum_{i,a}\nu_i\pi_a\tau_{ia}$
is fixed across fits. Neither fitting problem uses treated post outcomes.
`estimates_treatment` proves that adding treatment shifts every estimate
by $\theta$, even when the weights are tied. The paper's donor tuning is
also invariant. Data-dependent penalties using treated post outcomes would
require a separate argument.

Write $[L,U]$ for the observable interval of **optimizer outputs**.
With a proposed tolerance $\delta\ge0$ on $|D(w,\lambda,Y^0)|$,
`estimates_and_effects` gives two sharp sets.

| Assumption on untreated drift | Compatible weighted effects |
|---|---|
| At least one optimal fit meets the bound | $[L-\delta,U+\delta]$ |
| Every optimal fit meets the bound | $[U-\delta,L+\delta]$, possibly empty |

Necessity follows by translation. For sufficiency, subtract a candidate
constant effect from the observed treated block. This constructs an
admissible untreated panel for every point in the stated set. Restricting
potential outcomes to a bounded or discrete support can change sharpness.
For the example above, zero drift at some fit permits all of $[-1,1]$.
Requiring the bound at every fit first becomes feasible at $\delta=1$,
where it permits only zero.

The `DriftRule` instance uses the common `MeanModel` and `identify`
interface from [the DiD toolkit](DiDControlSensitivity.md). The estimand and
the observational model are separate. Choose the maintained restriction
explicitly. A change in tolerance is an ordinary argument to the same model.

**Attainability (EC1).** `BlockRule` uses `identifiedSet` through the shared
`identify` interface. A single admissible panel must realize all components of
a joint target. In `joint_effect_mean`, the treated post mean is 4. At zero
drift for some optimal fit, the attainable pairs of effect and untreated mean
are exactly $(x,4-x)$ for $x\in[-1,1]$. An effect of 1 and an untreated mean
of 5 are each possible separately. Their combination would predict 6.

For the average treatment effect on the treated, `mem_block_att_iff` uses
`identify rule Effect.att Y`. The treated post mean
comes from the same observed panel `Y` and the same block weights used
to define the effect. `identify_pool_att` preserves this choice when
the donor pool changes. A caller need only supply the panel and design.

## 4. Compare donor pools on one panel

Keep the same treated block, observations and target weights. Each donor
pool can use a different subset, penalty and drift bound. Pools may overlap.
`mem_donorPoolEffects_iff` proves that a **single** untreated full panel and
treatment schedule exist exactly when $|x-\theta|\le\delta_k$ for every
estimate $x$ in every pool $k$. The same constant shift works for all pools.

For a finite nonempty family of nonempty pools with nonnegative penalties,
`finite_donor_pool_bounds` gives attained extrema $L_*,U_*$ across the
union, even if that union has gaps. With one common tolerance, the sharp
set is $[U_*-\delta,L_*+\delta]$. The smallest compatible tolerance is

$$
\delta_{\min}=\frac{U_*-L_*}{2}.
$$

This number measures the discrepancy that the assumptions must allow.
At that threshold the set mechanically collapses to the midpoint.
The threshold provides no independent reason to believe that midpoint.

### Worked comparison with county data

Take the [mpdta teaching panel](https://bcallaway11.github.io/did/reference/mpdta.html)
at [this revision](https://github.com/bcallaway11/did/blob/9ead26b9d37c7f2bc202bebc4f5e8220ab7e8c13/data/mpdta.rda).
Use log teen employment for the 40 counties first treated in 2006. Fit the
three pre years 2003–2005 and evaluate 2006 only. Assume zero anticipation
for calendar eligibility. Recompute both fits and the paper ridge in each row.

| Control group | Count | SDID | All pre-date weights at fitted donor weights |
|---|---:|---:|---:|
| Never treated | 309 | −0.005213 | [−0.005522, −0.004839] |
| First treated in 2007 | 131 | +0.027296 | [+0.022614, +0.028775] |
| Both groups | 440 | +0.004127 | [+0.003886, +0.004161] |

The sign survives **every** choice of time weights within each row.
Switching comparison groups reverses it. All three exact fits are unique.
The last column deliberately includes suboptimal time weights. Adding the
time penalty from footnote 3 changes each exact estimate by less than
$10^{-12}$ log points on these stored outcomes.

To reproduce the diagnostic, evaluate the post gap minus each pre gap.
The smallest and largest of these three numbers give the last column.
For the fitted estimates the common tolerance threshold is 0.016255 log
points. Even allowing each row to pick its most favorable pre-date weights
leaves a minimum of 0.013726, half the distance between the nearest ends
of the first two rows. The third row lies entirely between those rows.

These are sample calculations with the stored outcomes, rounded here for
display. They illustrate the Lean bounds. They do not establish the truth
of no anticipation or any counterfactual restriction. The sample spread
includes sampling error, so it cannot by itself reject a population model.

[Reproduce the three fits and exact checks](https://github.com/vaguiarl/lean-did/tree/37c1c5b70b5465c0a1f5250a5b4d612972b95962/examples/synthetic-did)
or see [how to reuse a fit across targets](SyntheticDiDClosedForm.md#scaling-a-panel-analysis).
Rebuild the donor calculation when moving between rows of the table.
Changing the comparison group changes the regression and the tuning rule.

## 5. Inspect the economic and numerical assumptions

If untreated outcomes have unit and date effects, finite factors $u_{ik}v_{tk}$
and residuals $E$, `factor_error` gives

$$
D(Y)-\theta=\sum_k
  (\bar u_{Ik}-\bar u_{Ck})(\bar v_{Ak}-\bar v_{Bk})+D(E).
$$

The bars use $\nu,w,\pi,\lambda$ on their respective blocks. For each
factor, balance on either axis is sufficient if the residual contrast
vanishes. Different factors can balance on different axes. Approximate
balance with bounds $p_k,q_k$ on the two absolute gaps and $|D(E)|\le\epsilon$
gives the bound $\sum_k p_k q_k+\epsilon$ by `factor_error_le`. A small
pre-fit loss alone does not verify those latent restrictions.

For numerical work, `loss_gap_le` bounds objective suboptimality by
$w^\top g-\min_i g_i$ at a feasible vector with a centered residual, where
$g$ is the weight gradient of the full objective. With positive ridge,
`weight_error_le` also bounds squared distance to the optimal weights by
the gradient gap divided by the penalty. These are exact-real statements.
A floating-point implementation needs its own error checks.

If a solver stops early, `estimates_subset_Icc_of_certificates` bounds every
exact estimate using only the two feasible reports and checked inequalities.
With nonnegative ridge on each axis, first bound each donor's average of
the cell comparisons over the optimal date weights. Then bound the averages
of these lower and upper vectors over the optimal donor weights. Row bounds
may use different anchors, so the final endpoints need not be attainable.
The [two-by-two example](../MathEconLibTest/Econometrics/SyntheticDiDApproximateEstimates.lean)
shows that tied fits can attain both signs even with exact reports.

## 6. Transfer a simultaneous error bound

Fix the treated weights $\nu$ and post weights $\pi$. For each donor $c$
and pre date $b$, compare the treated change with that donor's change.
Write $\widehat d_{cb}$ for this sample comparison and $d_{cb}$ for its
population counterpart. `contrast_eq_cells` proves

$$
\widehat d_{cb}=\sum_{a\in A}\pi_a(\bar Y_{Ia}-Y_{ca})-(\bar Y_{Ib}-Y_{cb}),
\qquad D(w,\lambda,Y)=\sum_{c,b} w_c\lambda_b\widehat d_{cb}.
$$

Suppose the proposed effect $\theta$ satisfies $|d_{cb}-\theta|\le\delta_{cb}$
for **every** donor and pre date. On the joint event that all sampling
errors satisfy $|\widehat d_{cb}-d_{cb}|\le r_{cb}$,
`weighted_contrast_error_le` yields

$$
|D(w,\lambda,Y)-\theta|\le
\sum_{c,b} w_c\lambda_b(\delta_{cb}+r_{cb}).
$$

The researcher can choose both weight vectors after seeing the sample.
The proof holds for every pair of convex weights on the fixed donor and date
lists. In fact, `mem_band_iff_all_product_weights` recovers each underlying
restriction by putting all mass on one donor and one date. This explains
why a drift bound only at the optimal fit in section 3 is insufficient here.

If the joint sampling event fails with probability at most $\epsilon$,
`simultaneous_contrast_failure_le_of_joint` bounds the outer probability
of any failure by the same $\epsilon$, simultaneously over weights, drift
budgets and compatible targets. Marginal error bars alone do not supply that
premise. The result requires no independence between the sample and fitted
weights. It leaves the sampling design, covariance estimation and critical
values to a separate argument. The county table reports no confidence intervals.

## Build the examples

~~~sh
lake build MathEconLibExamples.Econometrics.SyntheticDiD \
  MathEconLibTest.Econometrics.SyntheticDiD \
  MathEconLibTest.Econometrics.SyntheticDiDAdoption \
  MathEconLibTest.Econometrics.SyntheticDiDClosedForm
~~~
