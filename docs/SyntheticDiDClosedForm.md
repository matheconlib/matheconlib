# The closed form for synthetic DiD

**If every donor and every pre-treatment date receives positive weight, the
unpenalized time regression alone gives the synthetic DiD estimate.** This
requires a strictly positive donor penalty. The fitted time intercept must be
included. The donor weights may vary with the penalty even as the estimated
effect stays fixed.

[Cancellation.lean](../MathEconLibExamples/Econometrics/SyntheticDiD/Cancellation.lean)
proves this result and the correction below. It concerns the numerical value
of the estimator. Causal interpretation still requires the assumptions in the
[synthetic DiD guide](SyntheticDiD.md). The objective is the one in
[Arkhangelsky et al., equations 2.1–2.3](https://www.nber.org/system/files/working_papers/w25532/w25532.pdf#page=6).
We use the displayed zero time penalty. Footnote 3's positive tie-breaking
penalty changes the identity.

## A small solve for the donor weights

Let $X$ have one row per donor and $T$ pre-treatment columns. Let $y$ be
the treated pre means, $P$ the donors' post means and $Y_+$ the treated
post mean. All post means use the same fixed post weights. Donor and date
weights each lie in a simplex. For donor penalty $r>0$, minimize

$$
\|a\mathbf{1}+X^\top w-y\|^2+r\|w\|^2.
$$

Remove the free intercept by subtracting each row's pre mean and the mean of
$y$. Call the resulting rows $x_i$ and target $z$.
[Profile.lean](../MathEconLibExamples/Econometrics/SyntheticDiD/Profile.lean)
proves the shift equivalence. For a proposed nonempty donor support $S$, set

$$
m=\frac1{|S|}\sum_{i\in S} x_i,\qquad
Z_i=x_i-m,\qquad
K=rI+\sum_{i\in S} Z_iZ_i^\top,\qquad
v=K^{-1}(z-m).
$$

Here $Z_i$ is written as a column vector. Compute the score for **every**
donor, including excluded donors,

$$
p_i=|S|^{-1}+Z_i^\top v.
$$

If the included scores are nonnegative and the excluded scores are nonpositive,
set $w_i=p_i$ on $S$ and zero elsewhere. This gives the unique fitted weights.
The scores on $S$ sum to one by centering. The centered residual is $-rv$,
so all included gradients agree and excluded gradients are at least as large.
[Threshold.lean](../MathEconLibExamples/Econometrics/SyntheticDiD/Threshold.lean)
proves the necessary and sufficient optimality conditions.
[SmallSystem.lean](../MathEconLibExamples/Econometrics/SyntheticDiD/SmallSystem.lean)
proves existence and uniqueness of $v$ without a rank assumption and constructs
a global optimum when the sign checks pass.

Try all donors first. If signs fail, change the support, recompute its mean
and system, and recheck **both** sets of signs. Simply setting negative weights
to zero and rescaling need not solve the original problem. With $N$ donors,
one dense pass costs $O(NT^2+T^3)$ arithmetic operations and requires a
$T\times T$ solve. The number of passes depends on the data. Support iteration
may cycle. A numerical implementation needs a fallback when certification fails.

## The time fit and the effect

For the time fit, center each original pre column and $P$ across donors to
obtain $F$ and $h$. For a proposed date support $L$ and time penalty $s\ge0$,
solve the following system when nonsingular.

$$
\begin{pmatrix}
 F_L^\top F_L+sI&\mathbf{1}\\
 \mathbf{1}^\top&0
\end{pmatrix}
\binom{\lambda_L}{\eta}
=
\binom{F_L^\top h}{1}.
$$

Set the other weights to zero. Check nonnegativity and
$F_t^\top(F\lambda-h)+\eta\ge0$ for every excluded date $t$.
Recover the intercept $b$ as the donor average of $P_i-X_i^\top\lambda$.
With zero time penalty a singular system can have many solutions. The
[optimizer range](SyntheticDiD.md) matters if they give different effects.
The county client checks seven nonempty date supports because $T=3$.
Exhaustive date enumeration is exponential in $T$.

Use predicted minus actual residuals $d=a\mathbf1+X^\top w-y$ and
$e=b\mathbf1+X\lambda-P$ in the original coordinates. For the time regression
effect $R=Y_+-y^\top\lambda-b$, synthetic DiD satisfies

$$
\widehat\tau-R=w^\top e.
$$

Write the two stationarity equations in half-gradient units as
$Xd+rw=p\mathbf1+u$ and $X^\top e+s\lambda=q\mathbf1+v_{\lambda}$.
The nonnegative slacks $u,v_{\lambda}$ vanish on positive weights. Multiply
the equations by $e^\top$ and $d^\top$ respectively and subtract. Both
residuals sum to zero, and the cross terms cancel. Hence

$$
r(\widehat\tau-R)=u^\top e-v_{\lambda}^\top d+s\lambda^\top d.
$$

When both fits are interior and $s=0$, the right side is zero. For a fixed
such time fit, changing the positive donor penalty has no effect on
$\widehat\tau$ as long as both donor fits are interior.
`contrast_eq_of_interior_ridges` proves this statement. It does not
establish uniqueness across tied time fits.

**A boundary example.** Take donor paths $(1,-1,2)$ and $(-1,1,-2)$
and treated path $(1,-1,3)$, with the last entry denoting the post period.
At $r=4,s=0$, the fitted vectors are $(3/4,1/4)$ and $(1,0)$.
The shortcut gives 2 and the actual estimate is $3/2$.
The [Lean example](../MathEconLibTest/Econometrics/SyntheticDiDClosedForm.lean)
checks the optima and both values.

## Repeated targets with one donor pool

If the donor outcomes, date design, post weights, time solution and penalty
are fixed, precompute $q_i=K^{-1}Z_i$ on the all-donor support and
$g=\sum_i e_i q_i$. For a new treated mean path, write $\Delta=z-m$.
When all scores remain nonnegative,

$$
\widehat\tau=Y_+-y^\top\lambda-b+g^\top\Delta.
$$

This formula retains the correction even if a date has zero weight.
`contrast_eq_affine_prediction` proves the aggregation for an affine donor
rule. For a quick sufficient check, let $L_j,U_j$ bound coordinate $j$ of all
the $q_i$. The theorem `affine_score_nonneg` justifies the test

$$
\frac1N+\sum_j\min(L_j\Delta_j,U_j\Delta_j)\ge0.
$$

The [changing-target example](../MathEconLibTest/Econometrics/SyntheticDiDClosedForm.lean)
keeps the two donor paths fixed and changes the treated path to $(q,-q,p)$.
For $q\in[-2,2]$ and any post mean $p$, at donor penalty 4 and zero time
penalty, the fitted donor weights are $(1/2+q/4,1/2-q/4)$, the time
weights remain $(1,0)$, and the estimate is $p-3q/2$. Setting $q=1$
and $p=3$ recovers the boundary example above.

After preparation, a passing check and the effect take $O(T)$ operations
when the treated means are available. A failed check calls for a donor scan.
Negative scores require a new fit on a different support. Changing donors,
the ridge, post weights or the time design can invalidate preprocessing.
In particular, the paper's ridge depends on the number of treated units.

## Scaling a panel analysis

Suppose a researcher wants an effect for each of several groups of stores
using the same untreated stores as donors. First fix the comparison window,
post weights, penalty and time solution. The following decisions apply to
each new group. If group size enters the penalty, check it before reusing a fit.

| What changed? | What can the client reuse? | What must the client check? |
|---|---|---|
| Only the treated post mean | The entire fit | Add the change in the post mean to the effect. |
| The treated pre means | The time solution and all-donor affine rule | Check the coordinate bound. If it fails, scan all scores before changing support. |
| Some donor scores are negative | The time solution | Solve on a revised support. Check every excluded donor for reentry and every included weight for nonnegativity. |
| The donor pool or the calendar | The same Lean theorems | Rebuild the numerical inputs and check comparison eligibility again. |

The [pinned numerical example](https://github.com/vaguiarl/lean-did/tree/37c1c5b70b5465c0a1f5250a5b4d612972b95962/examples/synthetic-did)
uses the [county panel](SyntheticDiD.md#worked-comparison-with-county-data).
On an Apple M1, fresh fits in Rust were **10.13–13.33×** faster than our
projected-gradient implementation with a final solve on the estimated support.
Both routes fit donor and time weights. For the 440-donor pool the median
fell from 558 to 55 microseconds. These are in-memory timings across three
pools with three pre-treatment dates. Speedups use paired medians.

For **256 targets per pool**, both routes reuse the time fit. Each timed
batch includes building the cache. The baseline scans scores and uses the
projected solver for support changes. The accelerated version uses the bound
and tries a small solve on a revised support. Across the pools the paired
median speedups were **46.54–55.48×**. Of 768 targets, 406 passed the bound,
142 more passed a full scan and 220 needed a new support. The largest
absolute effect difference between the two routes was below $1.3\times10^{-14}$.
The [timing controls](https://github.com/vaguiarl/lean-did/blob/37c1c5b70b5465c0a1f5250a5b4d612972b95962/examples/synthetic-did/measurements.txt)
attribute most of the gain to solving for changed supports. The bound alone
saved little. The resampled targets measure computational cost only.

A separate simulation with 100,000 donors and three pre dates took 13.18 ms
per direct fit versus 201.67 ms for the reference. It was designed to have
positive weights. The cost of finding a support on a different panel can be
much higher. In particular, the date enumeration used here does not scale
to long histories.

The [independent exact checks](https://github.com/vaguiarl/lean-did/blob/37c1c5b70b5465c0a1f5250a5b4d612972b95962/examples/synthetic-did/closed-exact.txt)
also explain why the correction matters. For the 2007 donor group one date
receives zero weight. Dropping the correction changes the estimate by about
0.00081 log points. For the other two groups the correction is exactly zero
on the stored outcomes.

## Using the proofs

~~~lean
import MathEconLibExamples.Econometrics.SyntheticDiD.Cancellation
import MathEconLibExamples.Econometrics.SyntheticDiD.Profile
import MathEconLibExamples.Econometrics.SyntheticDiD.SmallSystem

open MathEconLib.Examples.Econometrics.SyntheticDiD

#check isFit_center_iff
#check isFit_iff_support_kkt
#check existsUnique_smallSystem
#check exists_fit_of_smallSystem
#check residual_correction
#check contrast_eq_timeRegressionEffect_of_interior
#check contrast_eq_affine_prediction
#check affine_score_nonneg
~~~

The proofs use exact real arithmetic. A program that searches supports,
rounds intermediate results or times solves requires independent checks.
These identities confer no sampling guarantee or economic identification.
