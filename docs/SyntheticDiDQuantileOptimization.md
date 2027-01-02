# How close is a distributional synthetic control to the optimum?

Three checks answer different empirical questions. The first measures how much a
better optimizer could reduce the pre-treatment loss. The second bounds how much
the fitted pre-treatment curve could move. The third checks the reported
counterfactual itself. The first two can succeed even when the third fails.

## Which estimator?

For each pre-treatment date, take donor quantiles $x_c$ and treated quantiles
$y$ on a common finite set of ranks $k$ with masses $\mu_k\geq 0$ summing to one.
Let $Xw=\sum_c w_c x_c$. With a nonempty donor set, solve

$$
  \min_{w\in\Delta_C} L(w)=\|Xw-y\|_\mu^2,\qquad
  \langle a,b\rangle_\mu=\sum_k\mu_k a_k b_k.
$$

Use one vector for the whole curve at that date. There is no intercept or penalty.
Average the date-specific vectors with fixed simplex weights $\ell$ and predict
the post quantile at rank $u$ by $\sum_c \bar w_c Q_{c,+}(u)$. This follows
Gunsilius, [Distributional Synthetic Controls](https://doi.org/10.3982/ECTA18260)
([author manuscript, §3.1](https://drive.google.com/file/d/1vQJCaFNE9TY09ZAavQkB7X-rTlLkcO6_/view),
[open version, Definition 1](https://arxiv.org/html/2001.06118)).

For empirical inverse CDFs, include all donor and treated breakpoints. On each
interval between successive breakpoints every quantile is constant, so interval
lengths give the exact integrated empirical objective. Different dates may use
different grids for fitting. Normalizing lengths on a strict subinterval changes
the ranks being matched. An arbitrary grid for population curves requires a
separate approximation argument.

The [fixed-rank DiD extension](SyntheticDiDQuantiles.md) adds
$\sum_b\ell_b(Q_{Tb}(u)-\sum_c\bar w_c Q_{cb}(u))$ to the direct prediction.
The procedures agree exactly when this correction vanishes at every rank.
The extension needs its own identification and monotonicity checks.

## A stopping criterion in outcome units

Write $g_c=2\langle x_c,Xw-y\rangle_\mu$ and choose $s$ minimizing $g_c$
over **every** donor, including donors currently assigned zero weight. Set

$$
 G(w)=w^\top g-g_s.
$$

For every feasible $w$ and **every** minimizing $v$, the following chain holds.

$$
 0\leq\|Xw-Xv\|_\mu^2\leq L(w)-L(v)\leq G(w).
$$

Expand the square at $v$ and use the nonnegative directional derivative toward
$w$ for the first comparison. Expanding at $w$ and bounding $v^\top g$ below
by $g_s$ gives the second. Thus $G=0$ is necessary and sufficient for global
optimality. To guarantee a pre-treatment root-mean-square discrepancy of at
most $\tau$ from an optimal fitted curve, require an upper bound on $G$ of
at most $\tau^2$. This discrepancy excludes the residual at the optimum.

A solver can report a small step even far from optimality. Always check the
simplex and recompute the gap. If every gradient coordinate has absolute error
at most $\delta$, add $2\delta$ to the gap calculated from those coordinates,
accounting separately for arithmetic in that calculation. A cap or a numerical
stall with a large upper bound leaves the requested accuracy unresolved.

## Exact line search and a finite stopping bound

The [Frank–Wolfe direction](https://proceedings.mlr.press/v28/jaggi13.html)
moves toward the vertex $e_s$. Let $D=\|x_s-Xw\|_\mu^2$. On the feasible
segment the loss is exactly $L(w)-aG+a^2D$. Choose $a=1$ if $2D\leq G$
(including $D=0$), otherwise $a=G/(2D)$. The rule needs no inverse.

Any alternative feasible update is allowed if it achieves at most this line
search's loss. For example, transfer weight from a highest-gradient active
donor $j$ to $s$. Minimize $L(w)-a(g_j-g_s)+a^2\|x_j-x_s\|_\mu^2$
on $[0,w_j]$ and retain the better of the two candidates. The Lean theorem
takes the loss comparison as its hypothesis, so other accelerations can reuse it.

Let $R=\sum_k\mu_k(\max_c x_{ck}-\min_c x_{ck})^2$. From any simplex start,
the comparison implies $h_{t+1}\le h_t-aG_t+a^2 R$ for **all** $a\in[0,1]$,
where $h_t=L(w_t)-L(v)$. For integers $t,N\geq1$ Lean proves

$$
 h_t\leq \frac{4R}{t+2},\qquad
 \min_{N\leq t<2N} G_t\leq \frac{4R}{N}.
$$

Consequently, for positive $\varepsilon$, scan the gap each iteration and take
$N=\max(1,\lceil4R/\varepsilon\rceil)$. At least one scan by $2N-1$ will
pass in exact arithmetic. The last-iterate rate concerns the loss. The gap
bound concerns the best scan in the block. Both allow singular designs and
duplicate donors. The worst-case bound can be conservative.

## Scaling to large rank grids

* **Many donors.** Evaluate residuals and gradients with two matrix-vector
  products at cost $O(CK)$ per scan. No donor-by-donor matrix is needed.
* **Many ranks, moderate donor count.** Precompute
  $H_{ij}=\langle x_i-y,x_j-y\rangle_\mu$. Then $L=w^\top Hw$,
  $G=2(w^\top Hw-\min_i(Hw)_i)$ and $D=H_{ss}-2(Hw)_s+L$.
  For a dense grid, assembly costs $O(C^2 K)$ once. Each full scan costs
  $O(C^2)$ independently of the number of ranks. Empirical step functions
  also allow direct pairwise merges. Recheck the final answer on the raw curves.
* **Coarse first pass.** Average donor and treated quantiles with the same
  conditional masses inside each bin, and use bin masses in the coarse fit.
  The full loss error is at most $G_{\rm coarse}(w)+L_{\rm fine}(w)-
  L_{\rm coarse}(w)$. The correction is a weighted within-bin residual
  variance. One fine evaluation measures it. Refine when the bound is too
  large. A different rank range changes the estimand and falls outside this rule.

## Will the post-treatment estimate move?

Duplicate pre curves can have different post medians. Even with a unique
optimizer, nearly identical donors can yield a small gap and a large forecast
error. If $\|X(w-v)\|_\mu^2\geq\kappa\|w-v\|_2^2$ for $\kappa>0$,
then $\|w-v\|_2^2\leq G/\kappa$. Without this separation, check the
particular post quantity directly.

Let $z_c$ be a post donor quantile at the rank of interest, or another fixed
donor statistic entering linearly. Find any $a,b$ for which every donor
satisfies $|z_c-a-\langle b,x_c\rangle_\mu|\leq\rho$. Then

$$
 \big|(w-v)^\top z\big|\leq 2\rho+\|b\|_\mu\sqrt{G(w)}.
$$

The intercept cancels, the two weighted residuals contribute at most $2\rho$,
and Cauchy–Schwarz controls the rest. Check those residuals directly, even
if a linear system supplied the candidate $b$. Average the date-specific
bounds using the same pre-date weights as the estimator. For the corrected
DiD target use the donor changes in place of the donor levels, holding its
baseline weights fixed. A wide bound is inconclusive. Neither a narrow bound
nor exact optimality addresses sampling error or causal identification.

## A prediction bound from bin averages

Let $F$ be the compressed loss. For any report $w$ and full-grid optimizer
$v$, we have $F(v)\leq L(v)\leq L(w)$. At any anchor $a$, compute the
compressed gradient $g$ and choose $b$ and $\lambda\geq0$ such that
$z_c\leq b+\lambda g_c$ for every donor. The tangent inequality gives

$$
 v^\top z\leq b+\lambda\left(L(w)-F(a)+a^\top g\right).
$$

Apply the same argument to $-z$ for the lower endpoint. The two anchors
can differ. This only needs one full-grid loss evaluation for the report.
Using $F(w)$ instead of $L(w)$ can exclude the full-grid optimum. In the
[two-rank example](../MathEconLibTest/Econometrics/SyntheticDiDQuantilePredictionBounds.lean),
a compressed fit gives the second donor zero weight, while a full-grid
optimum gives it $1/5$. The certificate puts that weight in $[0,1/2]$ for
every full-grid fit.

## Lean entry points

Import `MathEconLibExamples.Econometrics.SyntheticDiD`. The declarations below
are in `MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile` except for the
generic `Descent` results in the parent namespace.

| Module | What a client can reuse |
| --- | --- |
| `QuantileFit` and `QuantilePanel` | `exists_fit`, `barycenter_average`, `monotone_barycenter` |
| `QuantileOptimality` | `gradient_eq_partialDeriv`, `distanceSq_eq_norm_sq`, `step_eq`, `fit_distance_le`, `isFit_iff_gradient_le` |
| `QuantileCertificate` | `gap_eq_simplex`, `isFit_iff_gap_zero`, `loss_gap_le_gap`, `fit_distance_le_gap`, `gap_le_approx_gap` |
| `SimplexDescent` | `Descent.step_min`, `Descent.Trace.last`, `Descent.Trace.gap_in_block` |
| `QuantileConvergence` | `iterates_safeguarded`, `loss_rate`, `stopping_rate`, `weights_bound`, `post_bound` |
| `QuantileGram` | `loss_eq_residualGram`, `gap_eq_residualGram`, `distanceSq_pure_eq_residualGram` |
| `QuantileCompression` | `compression_correction_eq`, `loss_gap_le_compressed_gap` |
| `QuantilePredictionBounds` | `prediction_mem_Icc_of_compressed` |
| `QuantileTransport` | `prediction_transport_bound`, `prediction_eq_of_affine_of_error_eq_zero` |

The [stability examples](../MathEconLibTest/Econometrics/SyntheticDiDQuantileStability.lean)
give exact ties and a near tie. Run both examples and the umbrella with

```sh
lake build MathEconLibExamples.Econometrics.SyntheticDiD \
  MathEconLibTest.Econometrics.SyntheticDiDQuantilePredictionBounds \
  MathEconLibTest.Econometrics.SyntheticDiDQuantileStability
```

The proofs are over real numbers. A floating-point implementation needs a
separate check of its inputs and output.
