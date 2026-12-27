# Quantile curves and a shared untreated distribution

**Does a synthetic DiD estimate of the mean survive once we ask for an entire
counterfactual distribution?** The answer can depend on the rank masses.
Even after correcting a crossing, the mean may move. The example below
separates those two restrictions and gives a sharp test for each.

For fitting large panels, the [optimization guide](SyntheticDiDQuantileOptimization.md)
gives a stopping criterion, a convergence rate and a separate bound on how much
a different optimal weight vector could change the reported counterfactual.

## Start with a two-cell example

Each row gives two values of a quantile step function. The lower value
carries mass 3/4 and the upper value carries mass 1/4.

| Cell | Lower rank interval | Upper rank interval | Mean |
| --- | ---: | ---: | ---: |
| Treated before | 1 | 2 | 5/4 |
| Treated after | 1 | 2 | 5/4 |
| Donor before | 0 | 3 | 3/4 |
| Donor after | 0 | 1 | 1/4 |

The ordinary mean DiD is $1/2$. The implied untreated mean is $3/4$.
Adding the donor's change separately at each rank to the treated baseline
gives $(1,0)$. Both coordinates are plausible in isolation, but a quantile
curve must be nondecreasing.

* **Shape alone.** With a common absolute error bound $e$, any admissible
  pair must satisfy $1-e \le g_1 \le g_2 \le e$. The least possible bound is
  $1/2$, attained only at $(1/2,1/2)$. This gives a mean effect of $3/4$.
* **Shape and the original mean.** Any nondecreasing pair with mean $3/4$
  must have $g_2 \ge 3/4$. Since $g_2 \le e$, the bound must be at least
  $3/4$. The constant pair $(3/4,3/4)$ attains it. The mean effect is again
  $1/2$.

The [Lean test](../MathEconLibTest/Econometrics/SyntheticDiDQuantile.lean)
checks the observed curves, the original contrast and both minimum errors.
It also checks a separate example with two individually valid predictions,
$(0,1)$ and $(2,3)$. A common curve needs error at least 1 even though
neither prediction crosses.

## Fit a distributional synthetic control

For a finite common rank grid $k$ with probability masses $\mu_k$, write
$x_{bck}$ for donor $c$'s quantile in pre date $b$ and $y_{bk}$ for the
treated quantile. For each date solve

$$
\min_{w_b\in\Delta_C}\ \sum_k \mu_k
\left(\sum_c w_{bc}x_{bck}-y_{bk}\right)^2.
$$

One weight vector applies to **all** ranks at a date. Average the fitted
vectors over pre dates and apply the result to the post donor quantiles.
Uniform pre-date weights give the averaging convention in Florian F.
Gunsilius, [Distributional Synthetic Controls](https://doi.org/10.3982/ECTA18260)
([§§3–5](https://arxiv.org/html/2001.06118)). The API keeps all optimal
choices in case of ties. The donor prediction is nondecreasing whenever the
donor curves are. It is a one-dimensional Wasserstein barycenter, which
generally differs from the quantile of a pooled sample.

**Reuse of the scalar solver.** The existing [least-squares fit](../MathEconLibExamples/Econometrics/SyntheticDiD/Fit.lean)
optimizes a free intercept. The distributional problem above has no intercept.
For each rank, form two regression rows by multiplying the predictors and
target by $+\sqrt{\mu_k}$ and $-\sqrt{\mu_k}$. With ridge zero and residual
$d_k=\sum_c w_c x_{ck}-y_k$, their loss is

$$
(a+\sqrt{\mu_k}d_k)^2+(a-\sqrt{\mu_k}d_k)^2
=2a^2+2\mu_k d_k^2.
$$

On a nonempty grid the optimum has $a=0$. The two optimization problems
have precisely the same minimizing donor vectors. This reduction transfers
the existence proof and the optimality criterion. Implementations can use
the original weighted loss directly, without physically duplicating data.

## Add a fixed-rank DiD restriction

This section adds a separate identifying assumption. Consider one treated
unit and one post date. Each specification $p$ supplies fixed donor weights
$w_p$ and baseline weights $l_p$. For excluded donors use zero mass.
The weights can come from the preceding fit or another rule. Define

$$
F_p(k)=\sum_b l_{pb}Q_{Tb}(k)+\sum_c w_{pc}
 \left[Q_{c,+}(k)-\sum_b l_{pb}Q_{cb}(k)\right].
$$

Filling the single missing untreated cell with $g$ gives untreated DiD
contrast $g(k)-F_p(k)$. A zero contrast at every rank identifies the curve
for one specification, subject to validity of the implied distribution.
For multiple specifications the maintained hypothesis is that one and the
same $g$ bounds every contrast in absolute value by $e$. This is stronger
than choosing a preferred pool or selecting one fit among ties.

Let $L_k=\max_{p,i\le k}F_p(i)$ and $U_k=\min_{p,j\ge k}F_p(j)$.
With all pools and ranks finite and nonempty, the least feasible bound is

$$
e_0=\frac12\max_{p,q,\ i\le j}\{F_p(i)-F_q(j)\}.
$$

Indeed, $F_p(i)-e\le g(i)\le g(j)\le F_q(j)+e$ is necessary.
Conversely, if every such inequality holds, $L-e$ and $U+e$ are the
smallest and largest feasible curves, both attained. At a fixed $e$ any
mean between their means is achieved by convex interpolation. Thus the least
error compatible with an untreated mean $m$ is

$$
\boxed{e_m=\max\{e_0,\ \textstyle\sum_k\mu_k L_k-m,\
                   m-\textstyle\sum_k\mu_k U_k\}.}
$$

To check a proposed mean effect, set $m$ equal to the observed treated
post mean minus that effect. To calculate the thresholds, take the maximum
and minimum over pools at each rank, then scan once forward for $L$ and
once backward for $U$. The shape term is $\max_k(L_k-\min_p F_p(k))/2$.
These scans take linear time in the number of pool–rank cells after fitting.
For context on the single-curve approximation problem see
[Stout on uniform isotonic regression](https://web.eecs.umich.edu/~qstout/abs/LinftyIsoRegLinear.html).

## What the calculation establishes

* For empirical quantile step functions, refine all cells to the union of
  their cumulative mass breakpoints. Use interval lengths as rank masses.
  Then the finite sums integrate these step functions exactly. A grid of
  selected percentiles generally yields an approximation.
* For the same weights at every rank, averaging the raw contrasts gives
  exactly the scalar contrast on the cell means. Refitting on means or
  altering the curve after fitting can change this identity.
* The additive fixed-rank restriction is an extension of the scalar comparison.
  [Kurisu, Zhou, Otsu and Müller, §6](https://sticerd.lse.ac.uk/dps/em/em636.pdf#page=18)
  study geodesic synthetic DiD with a different transport construction.
  We do not establish that these procedures agree.
* These are deterministic finite-grid statements conditional on the inputs.
  The thresholds measure incompatibility in outcome units. Sampling error,
  identification from structural assumptions, estimation with ties across
  specifications, and continuous-rank convergence require separate arguments.
  A difference of marginal quantiles does not identify the distribution of
  individual treatment effects.

## Lean entry points

~~~lean
import MathEconLibExamples.Econometrics.SyntheticDiD.QuantileEstimator

open MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile

#check isFit_iff_paired_isFit
#check exists_averageFit
#check barycenter_average
#check contrast_average
#check corrected_eq_iff
#check exists_completion_iff
#check exists_completion_mean_iff
#check exists_bandSelection_mean_iff
~~~

[Fit](../MathEconLibExamples/Econometrics/SyntheticDiD/QuantileFit.lean) and
[panel identities](../MathEconLibExamples/Econometrics/SyntheticDiD/QuantilePanel.lean)
can be imported separately. The [band criterion](../MathEconLibExamples/Econometrics/SyntheticDiD/QuantileBounds.lean)
and [mean restriction](../MathEconLibExamples/Econometrics/SyntheticDiD/QuantileMean.lean)
also work with arbitrary lower and upper endpoints. The
[estimator](../MathEconLibExamples/Econometrics/SyntheticDiD/QuantileEstimator.lean)
connects these results to the single missing distribution.
