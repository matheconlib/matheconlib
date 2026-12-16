# Empirical processes from single-observation assumptions

Suppose every household contributes a function $X_i(t)$, for example the gap between a proposed income floor $t$ and that household's income whenever the gap is positive. A researcher can choose a threshold after seeing the data. To analyze a supremum over thresholds, the random object of interest is the entire curve

$$
G_n(t)=n^{-1/2}\sum_{i=1}^n\{X_i(t)-E[X_i(t)]\}.
$$

The Lean results establish weak convergence in the **uniform norm** under the sufficient conditions below. A common notation, `empirical X μ`, also applies to vectors and random elements of a Hilbert space. The sample index in Lean starts at zero.

## Choose a theorem

| One observation | What to check beyond i.i.d. sampling and a finite second moment of the norm | Start here |
|---|---|---|
| A vector or an element of a separable real Hilbert space | No additional condition | [empirical_clt](../MathEconLib/Statistics/EmpiricalProcess/Centered.lean) |
| A compact family of continuous linear readings of that element | A continuous map from the parameter space into the continuous dual, with observations centered before applying the operator | [exists_gaussian_limit_paths](../MathEconLib/Statistics/EmpiricalProcess/Hilbert.lean) |
| A random continuous function on $[0,1]$ | $\operatorname{Var}(X_0(s)-X_0(t))\le B\lvert s-t\rvert^2$, or an $L^2$ Lipschitz envelope | [empirical_clt_interval](../MathEconLib/Statistics/EmpiricalProcess/Interval.lean) |
| A continuous function on a compact metric space | A variance bound and a deterministic bound on the sum of squared grid-edge lengths | [empirical_clt_of_increment_variance](../MathEconLib/Statistics/EmpiricalProcess/MeanSquare.lean) |
| A centered continuous function on a compact space with separable path space | Summable bounds on grid increments and their scaled second moments | [exists_gaussian_limit_of_grid_energy](../MathEconLib/Statistics/EmpiricalProcess/Grid.lean) |
| A centered continuous function with many grid edges | Sub-Gaussian initial readings and increments, with a summable entropy bound across levels | [exists_gaussian_limit_of_grid_entropy](../MathEconLib/Statistics/EmpiricalProcess/Entropy.lean) |
| A centered random element of a separable real Banach space | Compact simultaneous test balls and summable scaled test moments, or a separate proof of tightness | [tight_normalized_of_countable_tests](../MathEconLib/Statistics/EmpiricalProcess/CountableTests.lean) and [exists_gaussian_limit_of_tight](../MathEconLib/Statistics/EmpiricalProcess/Projection.lean) |

Here $L^2$ for paths means $E\|X_0\|_\infty^2<\infty$. The observations are Borel random elements with the measurability supplied by Lean's `IdentDistrib` and `MemLp`. No independence across different readings of a single household is imposed.

### The limiting object

The conclusion constructs a probability law $Q$ and proves convergence in distribution to the identity random variable on the canonical space with law $Q$. For every continuous linear functional $L$,

$$
L(G)\sim N\big(0,\operatorname{Var}(L(X_0))\big),\qquad G\sim Q.
$$

Zero variance is allowed. [Gaussian](../MathEconLib/Statistics/EmpiricalProcess/Gaussian.lean) supplies Mathlib's `IsGaussian` property and proves
$\operatorname{Cov}(L(G),M(G))=\operatorname{Cov}(L(X_0),M(X_0))$.
Choosing evaluations at $s$ and $t$ recovers the covariance kernel. [ContinuousPaths](../MathEconLib/Statistics/EmpiricalProcess/ContinuousPaths.lean) also handles finite contrasts and continuous linear transformations. The result concerns weak convergence of laws. It asserts no pathwise coupling of the data to a Gaussian process.

## How the proof works

**Common probability argument.** [Projection](../MathEconLib/Statistics/EmpiricalProcess/Projection.lean) applies Mathlib's real central limit theorem to each continuous linear functional. [Limit](../MathEconLib/Statistics/EmpiricalProcess/Limit.lean) uses Prokhorov compactness to obtain a cluster law from tightness. Every cluster law has the prescribed projections. Uniqueness of the dual characteristic function identifies that law, which yields convergence of the whole sequence. This step also works with non-Gaussian projection limits.

**Hilbert space.** Choose a finite-dimensional subspace $V$ so the residual $(1-P_V)X_0$ has small second moment. [FiniteApproximation](../MathEconLib/Statistics/EmpiricalProcess/FiniteApproximation.lean) builds the spaces from a dense sequence and uses dominated convergence. After centering, cross-terms from different observations have expectation zero. [SecondMoment](../MathEconLib/Statistics/EmpiricalProcess/SecondMoment.lean) therefore bounds the squared residual of the normalized sum by the same one-observation budget in expectation, uniformly in $n$. A bounded ball in $V$ is compact. [CompactApproximation](../MathEconLib/Statistics/EmpiricalProcess/CompactApproximation.lean) combines these approximations over countably many precisions and gives tightness. The proof uses no truncation schedule tied to sample size.

**Continuous paths.** For each resolution $j$, let $g_j:T\to T$ have finite range and let $g_j(t)\to t$. Count each distinct edge $(g_{j+1}(t),g_j(t))$ once. For a centered observation define

$$
D_j=\sum_{(u,v)\text{ an edge at level }j} E|X_0(u)-X_0(v)|^2.
$$

Choose positive $a_j$ with $\sum a_j<\infty$ and $\sum D_j/a_j^2<\infty$. The [simultaneous probability bound](../MathEconLib/Statistics/EmpiricalProcess/CountableTests.lean) gives a common high-probability set on which the initial values are bounded by $R$ and every edge increment by $Ra_j$. The bound on its complement is the sum of the initial second moments and the scaled edge energies, divided by $R^2$. The parameter $R$ is used only to prove tightness.

[GridCompact](../MathEconLib/Statistics/EmpiricalProcess/GridCompact.lean) bounds the reconstruction error uniformly by $R\sum_{k\ge j}a_k$ and discretizes the finitely many values on the grid. This proves compactness even for discontinuous grid maps. [GridEnergy](../MathEconLib/Statistics/EmpiricalProcess/GridEnergy.lean) discharges the choice of $a_j$ whenever $D_j\le C\rho^j$ for $0\le\rho<1$, by taking $a_j=s^j$ with $\sqrt{\rho}<s<1$.

For **raw paths**, the centered energy is exactly the sum of increment variances. On the unit interval, [IntervalGrid](../MathEconLib/Statistics/EmpiricalProcess/IntervalGrid.lean) verifies the geometric bound for lower dyadic approximations, including the endpoint 1. A random Lipschitz constant $D$ with $E D^2<\infty$ gives the variance bound with $B=E D^2$. The grids appear only in the proof. The resulting theorem concerns every threshold in the interval.

**Large grids.** A second route reduces the cost of adding edges if the one-observation tails are light. Assume the initial readings and edge increments $Z$ of the centered path satisfy $E\exp(\lambda Z)\le\exp(c_Z\lambda^2/2)$ for all real $\lambda$, with $c_Z>0$. On level $j$, let $N_j$ count distinct edges and let $v_j>0$ bound the edge proxies $c_Z$. [Entropy](../MathEconLib/Statistics/EmpiricalProcess/Entropy.lean) verifies a sufficient condition

$$
\sum_{j\ge0}\sqrt{2v_j\{\log(N_j+1)+j+1\}} < \infty .
$$

The expression under the sum is the new increment weight. It makes the sum of the exponential bounds on each level at most $e^{-j}$ before the two-sided factor. [SubGaussian](../MathEconLib/Statistics/EmpiricalProcess/SubGaussian.lean) proves that the one-observation proxies also bound the normalized sums and uses this summability to prove tightness. Edges can be highly dependent within an observation.

For example, if the number of edges grows at most exponentially in $j$ while $v_j$ decays geometrically, the displayed series converges. This illustrates why a logarithmic dependence on the edge count helps on multidimensional grids. Applications must verify the proxy and summability assumptions for their own grids.

## Two examples from Chernozhukov, Hong and Tamer

Numbering here follows the [authors' 2006 MIT working paper](https://hdl.handle.net/1721.1/63545), §2.2, p. 7. The journal article appeared in [Econometrica in 2007](https://doi.org/10.1111/j.1468-0262.2007.00794.x).

### Example 1. Interval data

A survey reports a bracket $[L_i,U_i]$ for each outcome. The population interval for its mean is $I=[E L,E U]$. For a proposed mean $\theta$ the sample criterion is

$$
Q_n(\theta)=(\bar L-\theta)_+^2+(\theta-\bar U)_+^2.
$$

What matters for coverage of the **whole** interval is the worst violation over $I$. Since $\bar L\le\bar U$, the two terms cannot both be positive. Moving to the left endpoint makes the first largest, and moving to the right makes the second largest. With $W_n=\sqrt n((\bar L,\bar U)-(E L,E U))$, the finite-sample identity and limit are

$$
\sup_{\theta\in I} nQ_n(\theta)
=\max\{(W_{n,1})_+^2,(-W_{n,2})_+^2\}
\ \Rightarrow\
\max\{(W_1)_+^2,(-W_2)_+^2\}.
$$

In [IntervalData](../MathEconLibExamples/Econometrics/CHT/IntervalData.lean), `worst_eq` proves the endpoint reduction and `statistic_clt` derives the limit described after (2.9) on p. 11. The assumptions are i.i.d. square-integrable endpoint pairs with almost surely ordered endpoints. $W$ is a single centered Gaussian vector with the covariance of $(L,U)$, including singular cases. An upward error in the lower mean and a downward error in the upper mean shrink the covered set. The opposite signs expand it.

For a first review pass, read `worst_eq` and `statistic_eq` for the finite-sample
reduction, then follow `statistic_clt` through the joint endpoint CLT
[`empirical_clt`](../MathEconLib/Statistics/EmpiricalProcess/Centered.lean) and the
Gaussian projection result
[`isGaussian_of_projectedGaussian`](../MathEconLib/Statistics/EmpiricalProcess/Gaussian.lean).

### Example 2. Interval outcomes in regression

For a candidate linear conditional mean $X^\top\beta$ and finitely many nonnegative instruments $Z_j$ formed from $X$, the paired moment inequalities use

$$
Z_j(L-X^\top\beta),\qquad Z_j(X^\top\beta-U).
$$

[IntervalRegression](../MathEconLibExamples/Econometrics/CHT/IntervalRegression.lean) stacks $Z_j L$, $Z_j U$, and each $Z_j X_k$ in a single observation. The moment path is a continuous linear image of this stack. `regression_clt` proves joint weak convergence of the centered moments in the uniform norm over a compact continuously parametrized coefficient family, all the instruments and both signs. The distributional assumptions are i.i.d. raw observations and finite second moments of the **products**. Neither bounded support nor independent instruments are required.

This verifies a functional convergence step relevant to condition M.2(c) in §4.2 of the working paper. It does not establish equivalence of arbitrary finite instruments to all conditional restrictions, the remaining growth and geometry assumptions of Theorem 4.2, or subsampling validity.

## A separate nonlinear application

[IncomeShortfall](../MathEconLibExamples/Econometrics/IncomeShortfall.lean) starts with i.i.d. incomes $Y_i\in[0,1]$. A household's contribution is $X_i(t)=(t-Y_i)_+$. It is bounded by one and Lipschitz with constant one. Applying the interval theorem gives a Gaussian limit for the entire shortfall curve even for a discrete income distribution. This is an additional illustration independent of the two paper examples.

## Reuse

The probability modules import Mathlib and one another. None imports the economic applications. Start with the entry point corresponding to your observation space above. To check the applications and their dependencies, run

```sh
lake build MathEconLibExamples.Econometrics.CHT.IntervalData \
  MathEconLibExamples.Econometrics.CHT.IntervalRegression \
  MathEconLibExamples.Econometrics.IncomeShortfall
```

## Scope and background

These are sufficient conditions at a fixed sampling law. The grid energy check can be demanding on high-dimensional parameter spaces. A class of discontinuous indicators, such as an unsmoothed empirical CDF, requires a different path-space argument. The results do not establish uniform validity under drifting data-generating processes, a general bracketing-entropy theorem, or a bootstrap functional CLT.

For context see [Chernozhukov, Hong and Tamer (2007)](https://doi.org/10.1111/j.1468-0262.2007.00794.x), [Chernozhukov's MIT lecture 12, p. 28](https://ocw.mit.edu/courses/14-385-nonlinear-econometric-analysis-fall-2007/664aaa38a886e642327a06ba00f9b04c_lecture12.pdf#page=28), and [the classical Lipschitz class example in the Wisconsin empirical-process notes](https://biostat.wisc.edu/~lmao/STAT741/Lecture%202_handout.pdf#page=15). The last reference gives a broader parametric result via bracketing. The Lean proofs here use the explicit compact approximations above.
