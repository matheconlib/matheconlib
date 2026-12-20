# Higher-order FRAC and two-step BLP demand estimation

**Every linear coefficient can still be estimated by IV, conditional on the nonlinear parameters.** Freeing all higher-order coefficients changes the model. With one symmetric random coefficient, the fourth-order fit adds one cubic equation and an endpoint comparison. That gives an analytic solution for the approximation. We use it to start a fast fit of the original demand equations.

The [executable example](mixed_logit_frac.py) offers a second route to the full demand estimate. Interpolate IV moments on short intervals and solve a cubic on each one. Under the conditions below the global estimates converge to the exact finite-sample minimizer. This avoids assuming that the Taylor series about homogeneous logit converges everywhere.

## What survives linear IV?

Fix one GMM step, instruments $Z$, linear regressors $X$, $n$ product-market observations and a symmetric positive semidefinite weight $W$. Write

$$
y(\theta)=Z^\top\delta(\theta)/n,\qquad
A=Z^\top X/n,\qquad
H=(A^\top WA)^{-1}A^\top W,\qquad P=I-AH.
$$

Assume $A^\top WA$ is invertible for this formula. At **every** candidate $\theta$, including when $\delta$ is the full inverse, the solution is $\hat\beta=Hy$ and the remaining loss is $\|Py\|_W^2$, where $\|g\|_W^2=g^\top Wg$. The cross term vanishes by the normal equations. If $y=y_0+Y\phi(\theta)$, both the fitted coefficients and the residuals are affine in the features $\phi$. This works at any finite expansion order.

Minimize the loss over a free feature vector $z$. If the free optimum $z_*$ is unique, **the structural fit can attain that loss if and only if there is a feasible $\theta$ with $\phi(\theta)=z_*$**. With several free solutions, one feasible optimum suffices. This diagnostic concerns the chosen feature model at a common weight. A discrepancy alone cannot reject a population model.

[MixedLogitProfile.lean](../MathEconLibExamples/Econometrics/MixedLogitProfile.lean) proves the normal-equation decomposition, feature formulas and attainment result for arbitrary finite features. It states the linear-map conditions directly, so users can supply another valid solver.

## A dispersion parameter and its square

Include the outside good with $x_0=0$, $\delta_0=0$ and positive share $s_0$. The two equally likely tastes shift utility by $\pm\sigma x_j$. Put $v=\sigma^2$, $m=\sum_j s_jx_j$ and $\mu_3=\sum_j s_j(x_j-m)^3$. The outside good contributes $-s_0m^3$ to $\mu_3$.

At fixed shares, write $h$ for half the posterior log odds of the positive type after nonpurchase. The [two-type inversion](MixedLogitGMM.md#what-is-recovered) gives

$$
\sum_j s_j\tanh(h+\sigma x_j)=0,\qquad
\delta_j=\log(s_j/s_0)+\log\cosh h-\log\cosh(h+\sigma x_j).
$$

At the origin the first equation has derivative one in $h$. Its local analytic solution is odd by symmetry. Expanding $\tanh$ gives $h=-m\sigma+\mu_3\sigma^3/3+O(\sigma^5)$. Substituting into $\log\cosh z=z^2/2-z^4/12+O(z^6)$ gives

$$
\delta_j=\log(s_j/s_0)+L_jv+C_jv^2+O(v^3),\qquad
L_j=x_j(m-x_j/2),\quad
C_j=\frac{(x_j-m)^4-m^4}{12}-\frac{x_j\mu_3}{3}.
$$

[MixedLogitExpansion.lean](../MathEconLibExamples/Econometrics/MixedLogitExpansion.lean) checks the polynomial substitutions, cancellations and a conditional root error bound. The analytic Taylor argument above is given here in ordinary mathematics. Lean also verifies an **actual-share counterexample**. With one product, $s_1=1/4$ and $x_1=1$, the approximation is $\log(1/3)-v/4-v^2/192$. At $\sigma=4$, even the higher type has index $\log(1/3)-4/3$. Both purchase probabilities fall below $1/4$. This rules out global exactness of that truncation.

For the fourth-order estimate let $R=PZ^\top[\delta^{(0)},L,C]/n$ and $G=R^\top WR$, indexed from zero. The free IV features are $(a,b)$, but the same dispersion generates **both**, so $a=v$ and $b=v^2$. Compare $v=0$, $v=V$ and all interior real roots of

$$
4G_{22}v^3+6G_{12}v^2+2(G_{11}+2G_{02})v+2G_{01}=0.
$$

Evaluate the squared residual at each candidate. If the derivative vanishes identically, either endpoint suffices. [MixedLogitPolynomialGMM.lean](../MathEconLibExamples/Econometrics/MixedLogitPolynomialGMM.lean) proves this global rule over the reals. Its example $a^2+(b-1)^2$ has unrestricted minimum zero and constrained loss at least $3/4$. For a scalar order-$2k$ polynomial in dispersion with only even powers, the analogous derivative in $v$ has degree at most $2k-1$. Several dispersions generally require joint optimization.

## Two routes to the untruncated demand equations

**For speed**, solve the fourth-order problem once. At this starting point, replace the polynomial by actual demand inversion. Refine in **variance** $v$. With $g=Py$, use $g'=PZ^\top\partial_v\delta/n$. Divide the [Rust worker](mixed_logit_inverse.rs)'s dispersion derivative by $2\sigma$ for $\sigma>0$. At zero use $\partial_v\delta=L$ directly. This avoids the zero dispersion derivative at homogeneous logit. Take one Gauss–Newton step, then secant steps on $g'^\top Wg$, clipping to the variance interval and checking one-sided signs at its endpoints. Recompute the market-clustered weight and repeat from the first estimate. The code stops on failed refinement and omits interior standard errors at a boundary. A small score alone cannot certify a global minimum.

**For global approximation**, take a closed dispersion interval. Divide it into $M$ cells. Invert the model at the $2M+1$ endpoints and midpoints once. Cache the moment targets $y$ across both stages. In local coordinates $0\le u\le1$, use

$$
\widetilde y(u)=y_0+(4y_{1/2}-3y_0-y_1)u+2(y_0-2y_{1/2}+y_1)u^2 .
$$

Apply $P$ to these three coefficients, use the same cubic with upper bound one, then compare across cells. This minimizes the entire surrogate in exact arithmetic. At each stage the code refreshes utilities, coefficients, derivatives, residuals and reported loss by full inversion at the selected dispersion. A zero share error here only checks inversion at that point.

## What converges for general mixed logit?

The result concerns numerical approximation for a **fixed sample and weight**. Take finite menus and markets, positive observed shares, a fixed probability law over types and measurable taste shifts continuous in the parameter for almost every type. The nonlinear parameter belongs to a compact metric space $K$. Normalize outside utility to zero. Suppose the exact profiled criterion has a unique global minimizer on $K$.

1. [Forward shares](../MathEconLibExamples/Econometrics/MixedLogitForward.lean) are jointly continuous in parameters and normalized exponential attractions. Each conditional probability is bounded by one, so dominated convergence works even for unbounded taste draws.
2. [Inversion](../MathEconLibExamples/Econometrics/MixedLogitContinuity.lean) is continuous. The graph of the inverse in the closed attraction simplex is a closed level set of forward shares. Compactness of that simplex and uniqueness give continuity. Positive shares allow conversion back to normalized log odds.
3. Take a fixed matrix $D$ with $D^\top D=W$. Supply the rows of $DPZ^\top/n$ as weights in [the demand theorem](../MathEconLibExamples/Econometrics/MixedLogitDemandLimit.lean). Then $g=DPy$ is continuous and $\|g\|_2^2$ is the profiled objective. The theorem supplies positive sampling radii for uniform component error at most $1/(k+1)$ at approximation step $k$.
4. [Quadratic interpolation](../MathEconLibExamples/Econometrics/MixedLogitInterpolation.lean) has absolute weight sum at most $5/4$, attained at $u=1/4$. If each node differs from the target by at most $e$ per residual, the interpolated error is at most $d=5e/4$. For $q$ residuals bounded in absolute value by $B$, the uniform loss error is at most $\epsilon=q d(2B+d)$.
5. [Global minimization](../MathEconLibExamples/Econometrics/MixedLogitLimit.lean) to tolerance $\tau$ then gives exact loss within $2\epsilon+\tau$ of the minimum. As both errors vanish, compact separation implies convergence to the unique minimizer. The loss bound itself requires no uniqueness.

For a scalar interval, choose cell widths below the corresponding radii. For general compact $K$, choose a finite net at each required radius. All three nodes can coincide at the nearest point, reducing the surrogate search to comparing finitely many values. The general theorem permits this construction. The cubic speed advantage is specific to a scalar cell. The radii are existential, so no fixed grid is certified by the theorem.

The exact demand estimate is therefore available **as a limit of global surrogate solutions** under these assumptions. The procedure still needs inversions at the nodes. For a second GMM step one also needs convergence of the estimated weight and stability of the normal equations. For example, continuity of the covariance rule and nonsingular limiting covariance and normal matrices suffice when the first-stage estimates converge. [The two-step error result](../MathEconLibExamples/Econometrics/MixedLogitGMM.lean) takes weight error as an input. Neither automatic weight stability nor a global convergence guarantee for the local secant solver is assumed here.

## Credit and scope

[Salanié and Wolak, Appendix B.1, pp. 74–75](https://bsalanie.github.io/files/FRAC_17June2022.pdf#page=74) already derive higher-order FRAC terms, including quadratic products of variances at fourth order, and discuss how to handle the nonlinearity. Their [software notes](https://bsalanie.github.io/frac-blp/index.html) distinguish computing higher-order regressors from estimating with them. Profiling has a long history in [separable nonlinear least squares](https://iopscience.iop.org/article/10.1088/0266-5611/19/2/201).

The contribution here is a checked specialization and executable comparison. A targeted search found no direct match for the entire combination of restricted cubic fitting and cellwise interpolation of BLP moments. We make no priority claim. These results concern demand-side estimation. Identifying tastes from data, validating instruments, inference at a boundary and estimating supply require separate arguments.

## Reproduce the comparison

Use the [Python environment](MixedLogitGMM.md#run-it) and rustc from the companion example. From the repository root run

~~~sh
lake build MathEconLibExamples.Econometrics.MixedLogitProfile \
  MathEconLibExamples.Econometrics.MixedLogitExpansion \
  MathEconLibExamples.Econometrics.MixedLogitPolynomialGMM \
  MathEconLibExamples.Econometrics.MixedLogitDemandLimit
for seed in 601 602 603; do
  python docs/mixed_logit_frac.py --seed "$seed" --repeats 5 --pyblp
done
python docs/mixed_logit_frac.py --stress
~~~

Each main panel has 180 markets, six products, nonpurchase, two equiprobable types and simulated $\sigma=1.05$. The estimation interval is $[0,2.5]$ in dispersion. The same eight instruments, first weight, market-clustered update and linear index are used throughout. Each estimate updates its own weight. Compare the coefficients and the original shares rather than ranking the methods by losses evaluated under different weights.

For seed 601 the free first-step regression returned $(a,b)=(1.25170,2.25138)$, giving $b-a^2=0.68463$. The fourth-order constraint matters in this sample.

| Two-step method | Final dispersion, seed 601 | Panel inversions per fit | Median ms |
|---|---:|---:|---:|
| Second-order IV | 0.98763959 | 0 | 0.325 |
| Restricted fourth order | 1.06254960 | 0 | 0.414 |
| 4 cells | 1.04662317 | 11 | 1.66 |
| 16 cells | 1.04552019 | 35 | 4.49 |
| 64 cells | 1.04550204 | 131 | 16.15 |
| Fourth order + full refinement | 1.04550171 | 8 | 1.17 |
| Rust baseline | 1.04550171 | 15–16 | 2.72 |
| PyBLP | 1.04550171 | Package-managed | 2,017 |

The two approximation rows use no inversions. The cell rows include node sampling and one full refresh per stage. The refined and baseline rows solve the original demand equations with the same Rust worker. The baseline uses L-BFGS-B, as does the PyBLP comparison. The refined fit starts from the fourth-order IV estimate and uses a different optimizer. Its speed gain combines initialization, optimizer and linear algebra changes.

Across both stages on all three seeds, maximum absolute differences between refinement and PyBLP were below $3.1\times10^{-10}$ for coefficients, $3.2\times10^{-12}$ for clustered standard errors and $4.0\times10^{-10}$ for scaled objectives. The driver also checks utilities, moments and weights. On seed 601, maximum absolute forward share error fell from 0.00808 at second order to 0.00374 at fourth order and below $3\times10^{-14}$ after full refinement.

Timing uses an Apple M1 and the [companion versions and timing boundaries](MixedLogitGMM.md#local-comparison-with-pyblp). Repeat the three-seed loop twice. Each run has one warm-up and five timed fits per method. The table takes the median of the six run medians. Fits include both steps, the weight update, standard errors and worker communication. They exclude setup, compilation and independent checks. Local background load varied. PyBLP supports broader models and diagnostics. For assessing the numerical change here, the comparison with the same Rust worker is more informative.

The separate 80-panel check uses seeds 610–629 at each simulated dispersion. Entries are absolute differences in fitted dispersion relative to the 64-cell estimate, which is itself an approximation.

| Simulated dispersion | Mean second-order gap | Mean fourth-order gap | Maximum refined gap |
|---:|---:|---:|---:|
| 0.25 | 0.000965 | 0.0000187 | 0.00000374 |
| 1.05 | 0.05891 | 0.01728 | 0.00000054 |
| 1.75 | 0.20970 | 0.18992 | 0.00000014 |
| 2.25 | 0.36645 | 0.19307 | 0.00000013 |

One low-dispersion fit reaches zero. At high dispersion, fourth order still differs materially from the full fit. The code tests degenerate and multiple-root cases, compares 64 random cell problems against dense grids and checks the expansion at two small dispersions on each main panel. Floating-point root finding, secant convergence and inferential validity are outside the Lean proofs.
