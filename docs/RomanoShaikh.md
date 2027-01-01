# Simultaneous inference for an identified set

A confidence region can cover each fixed parameter value with high probability
and still miss some part of the identified set. The target here is one event
$I(P)\subseteq C_n$. Interpret a parameter value as a null hypothesis. Missing
any true value is then a familywise error. The same critical value protects
all surviving true values, even after the procedure discards some false ones.

The reference is [Romano and Shaikh (2010), Econometrica 78, 169–211](https://doi.org/10.3982/ECTA6706)
([author PDF](https://home.uchicago.edu/~amshaikh/webfiles/idset.pdf)).
Throughout, $p=1-\alpha$ is **coverage**. In the notation of
[Chernozhukov, Hong and Tamer (2007), Econometrica 75, 1243–1284](https://doi.org/10.1111/j.1468-0262.2007.00794.x),
the argument of the quantile is the coverage level itself.

## Choosing an entry point

The identified-set results live in `MathEconLib.Statistics.RomanoShaikh`.
For a scalar statistic or a different block design, start with the
[standalone subsampling guide](Subsampling.md). It includes a sample-mean
interval proved from the iid central limit theorem for two block designs.

| Application | Lean entry point | What the model supplies |
| --- | --- | --- |
| Arbitrary step-down critical values, Theorem 2.1 | [`stepDown_level`](../MathEconLib/Statistics/RomanoShaikh/Coverage.lean) | Comparison with the true-set critical value and control of true-set error |
| Fixed sampling law, Theorem 2.2 | [`pointwise`](../MathEconLib/Statistics/RomanoShaikh/Coverage.lean) | Weak convergence of the true-set maximum and CDF continuity at its smallest $p$-quantile |
| Class of sampling laws, Theorem 2.3 | [`uniform`](../MathEconLib/Statistics/RomanoShaikh/Coverage.lean) | The one-sided block versus full-sample CDF comparison in (21) |
| Function of the identified set, Theorem 2.4 | [`profile_pointwise` and `profile_uniform`](../MathEconLib/Statistics/RomanoShaikh/Profile.lean) | The corresponding assumptions for the profiled statistic |
| Unbounded scores away from the true set | [`Extended.pointwise` and `Extended.uniform`](../MathEconLib/Statistics/RomanoShaikh/Extended.lean) | A finite measurable supremum on the true set |
| One preliminary estimate, or repeated CHT updates | [`pointwise_sublevel` and `CHT.pointwise_updates`](../MathEconLib/Statistics/RomanoShaikh/CHT.lean) | The pointwise assumptions plus an initial threshold growing in normalized units |

For the subsampling theorems, construct a [`Sample`](../MathEconLib/Statistics/Subsampling/Calibration.lean)
from the probability measure and the measurable i.i.d. observations. The observation
type is any measurable space. Supply a `Score` that evaluates $T_n(\theta)=a_n\widehat Q_n(\theta)$
on a vector of length $n$. The same function is called at length $b$ on each block,
so centering and scaling that depend on sample size belong inside the score.
Use `BlockRate` to show $b\to\infty$ and $b/n\to0$, with $b\le n$. The checked
[`sqrt_blockRate`](../MathEconLib/Statistics/Subsampling/Asymptotic.lean) is one example.

The [real-valued implementation](../MathEconLib/Statistics/RomanoShaikh/Procedure.lean)
takes `Regular T I`. This requires nonempty $I$, an upper bound over parameters for
each data vector, and measurability of the supremum over $I$. The bound may depend
on the data and on $n$. The extended implementation counts the blocks on which
all candidate scores lie below a proposed threshold. If no finite threshold
crosses level $p$, it assigns $+\infty$. Neither algorithm needs $I$ as input.
The proof uses $I$ to describe the law of the statistic for the true nulls.

## How one probability protects the whole path

For a candidate set $K$ and each size-$b$ subset $s$, form
$Z_s(K)=\sup_{\theta\in K}T_b(X_s,\theta)$. Use the smallest empirical
$p$-quantile $r(K)$ over **all** these subsets, in the original sample order.
Starting at $\Theta$, keep the parameters with $T_n(\theta)\le r(K)$.
A tie survives. Enlarging $K$ raises every block maximum weakly and therefore
raises its [empirical quantile](../MathEconLib/Statistics/EmpiricalQuantile.lean) weakly.

If the initial set contains $I$ and the full-sample maximum on $I$ is at most
$r(I)$, induction shows that every stage contains $I$. Thus for a preliminary
set $S_0$, writing $P^*$ for outer probability,

$$
P^*(\text{any true value lost})
\le P^*(I\nsubseteq S_0)+P^*\!\left(\sup_{\theta\in I}T_n(\theta)>r(I)\right).
$$

[`StepDown`](../MathEconLib/Statistics/RomanoShaikh/StepDown.lean) proves the inclusion
for arbitrary parameter spaces. [`Stopping`](../MathEconLib/Statistics/RomanoShaikh/Stopping.lean)
shows the intersection over finite stages agrees with repeated deletion, including
after an empty stage. For a finite space the algorithm stops after at most
$|\Theta|$ deletions. For infinite spaces the intersection defines the report.
There is no assumption that the algorithm stops in finite time.
Outer miss control implies inner coverage. With measurable events these are
ordinary probabilities.

## The subsampling proof

Let $R_m$ denote the maximum over $I$ at size $m$, and $J_m$ its CDF.
The following finite-sample inequality is the key intermediate result in
[`calibration_bound`](../MathEconLib/Statistics/Subsampling/Calibration.lean).
For a deterministic $c$, $\delta>0$, $1\le b\le n$, if
$\Pr(R_b<c)\le p-\delta$ and $\Pr(R_n\le c)\ge p-\eta$, then

$$
P^*(R_n>r(I))\le 1-p+\eta+\frac{1}{\lfloor n/b\rfloor\delta^2}.
$$

The event on the left requires either $R_n>c$ or $r(I)<c$. The latter
requires an unusually large fraction of block scores **strictly** below $c$.
This choice of strict inequality keeps atoms at $c$ out of the deviation event.
The [all-subsets bound](../MathEconLib/Statistics/Subsampling/Tail.lean) averages
rows of disjoint blocks over permutations. Each row contains $\lfloor n/b\rfloor$
independent indicators. Different rows can be dependent. The [reindexing identity](../MathEconLib/Statistics/Subsampling/AllSubsets.lean)
recovers exactly the average over unordered subsets. A variance bound and
Chebyshev's inequality finish the argument. No moment bound on $R_m$ is used.

The [population thresholds](../MathEconLib/Statistics/Subsampling/Threshold.lean)
explain the difference between the two asymptotic results.

* At one law, take $c$ just below the first limiting quantile crossing. Weak
  convergence and continuity at that crossing supply the two inequalities.
  No strict increase to the right of the quantile is needed.
* Uniformly, require that for each $\delta>0$, eventually for **all** laws and
  all $x$, $J_b(x,P)\le J_n(x,P)+\delta$. Take the lower $(p-\delta)$-quantile
  of the block law. The comparison gives $\eta=2\delta$. This allows atoms.
  [`uniform_limit`](../MathEconLib/Statistics/RomanoShaikh/Limits.lean) puts the
  infimum over laws inside the lower limit over sample sizes.

For a function $f$, Algorithm 2.2 first computes
$\inf_{\theta:f(\theta)=\lambda} T_n(\theta)$ and then maximizes over
$\lambda\in f(I)$. Take the codomain to be the range of $f$ so each fiber is
nonempty. This implementation assumes real bounds and measurable profiled
suprema. Projecting an already constructed region is a separate conservative
option covered by `measure_image_error_le`.

## Recovering CHT

[`oneStep_eq_stage_one`](../MathEconLib/Statistics/RomanoShaikh/Pilot.lean)
identifies a single update from a pilot with stage one, where stage zero is the
pilot. Starting from the whole space gives the first Romano–Shaikh update.
Starting from an estimated set gives the construction in Remarks 2.5–2.6.
In general these two starting sets produce different critical values.

For the strict sublevel pilot $\{\theta:\widehat Q_n(\theta)<\eta_n\}$, weak
convergence makes $R_n$ tight. If $a_n\eta_n\to\infty$, `sublevel_covers` derives
the needed containment probability. The estimate need not be independent of
the blocks. The condition $\eta_n\to0$ matters for a shrinking estimate and
is unnecessary for this lower coverage bound.

The [published recursion on p. 1258](../MathEconLib/Statistics/RomanoShaikh/Iteration.lean)
also permits re-expansion. With $q_n=\inf_\theta T_n(\theta)$ and slack
$\kappa_n\ge0$, it evaluates the next critical value on

$$
\{\theta:T_n(\theta)\le\max(c_{\ell-1},q_n)+\kappa_n\}.
$$

`CHT.pointwise_updates` bounds the chance that **any** positive update misses a
true value, for both the raw and expanded reports, if the initial expanded
threshold diverges in probability. `CHT.diverging_expansion` obtains this from
lower-tail tightness of the starting cutoff and diverging deterministic slack.
Setting $c_0=q_n$ and $\kappa_n=0$ yields the argmin pilot. Its identity is
proved separately. Applying the coverage transfer in that case requires a
justification of containment, or a different calibration argument.

These results concern simultaneous lower coverage. They leave exact CHT
coverage, consistency of the cutoff, model-specific limit theory, Monte Carlo
subsampling and dependent data for separate arguments.

## Checked applications

* [Interval observations](../MathEconLibExamples/Econometrics/IdentifiedInterval.lean).
  For lower and upper means $L,U$ in $[0,1]$, the identified set is $[L,U]$.
  The largest scaled moment violation occurs at an endpoint. Lean proves the
  formula and its measurability. The application states the remaining
  distributional assumptions explicitly.
* [Stochastic interval data](../MathEconLibExamples/Econometrics/CHT/SubsamplingCoverage.lean).
  For i.i.d. square-integrable ordered endpoint pairs with $L<U$ in $[0,1]$,
  the true-set maximum is the square root of the CHT statistic. The CHT
  central limit theorem gives its oracle law. If the target level exceeds
  the limiting CDF at zero, the first quantile crossing is positive. The CDF
  is continuous there. The all-subsets and consecutive-block procedures
  both give asymptotic lower coverage of the whole interval at that level.
  Their finite-sample cutoffs and reported regions can differ.
* [Deterministic interval censoring](../MathEconLibExamples/Econometrics/IntervalCensoring.lean).
  Every observation reports the same bounds. The oracle law is a point mass
  at zero for every sample size. The uniform theorem applies across all intervals
  even though the limiting CDF is discontinuous at zero.
* [Regression checks](../MathEconLibTest/Econometrics/RomanoShaikh.lean).
  A three-hypothesis example retains a tie at the first step and deletes it at
  the second. Another check specializes uniform coverage to $p=0.95$ and
  $b_n=\lfloor\sqrt n\rfloor$.

Run the focused checks from the repository root.

```sh
lake build +MathEconLib.Statistics.RomanoShaikh.Extended \
  +MathEconLibTest.Econometrics.RomanoShaikh
```
