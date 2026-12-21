# Joint estimation of automobile demand and supply

How much faster can a two-step BLP estimate run while preserving its economic conclusions? On one Apple M1, the median solve took **0.742 seconds with seven native workers**, **2.450 seconds with one**, and **110.297 seconds in three archived single-worker PyBLP runs**. The two estimates flag the same profitable price changes on the supplied integration rule. Changing the rule can reverse the recommended direction of a price change.

[Mathematical derivation and Lean proofs](Mathematics.md) · [Run the benchmark](#run-the-benchmark) · [Inspect the 27 estimates](results/coefficients.csv) · [Check the numerical differences](results/accuracy.csv) · [Examine the pricing experiment](Supply.md)

This example uses the [automobile files distributed with PyBLP](https://pyblp.readthedocs.io/en/stable/_api/pyblp.data.html) and the demand and ownership structure of [Berry, Levinsohn and Pakes (1995)](https://doi.org/10.2307/2171802). Its target is agreement on the specification below. The [two-type example](../MixedLogitGMM.md) has a scalar posterior inverse. Here tastes have five correlated random coefficients and a separate income-dependent price term. The code solves the full vector of mean utilities.

## From theorems to calculations

The [mathematical guide](Mathematics.md) follows the share and pricing equations from the literature to Lean and Rust. The [five small Lean applications](../../MathEconLibTest/Econometrics/MixedLogitAutomobile.lean) work without the data or the native toolchain.

For year $t$, suppress the market subscript and normalize outside utility to zero. Conditional on draw $i$, systematic inside utility is
$$
v_{ij}=\delta_j+x_j^\top L\nu_i-\alpha p_j/y_i,\qquad
\delta_j=x_j^\top\beta+\xi_j,\qquad
\log c_j=z_j^\top\gamma+\omega_j.
$$

1. **Evaluate shares using two matrix-vector products.** Write $a_{ij}=v_{ij}-\delta_j$. At a trial taste vector, choose reference utilities $d$ and row shifts $b_i$. Cache $F_{ij}=\exp(d_j+a_{ij}-b_i)$ and $o_i=\exp(-b_i)$. For $u_j=\exp(\delta_j-d_j)$, the share vector is
   $$s=u\odot F^\top\!\left[w\oslash(o+Fu)\right].$$
   Division and multiplication outside matrix products are componentwise. Scaling the outside option along with inside goods preserves shares. [`share_eq_mixedLogit`](../../MathEconLibExamples/Econometrics/MixedLogitAutomobile.lean) proves this identity even for weights that do not sum to one. [Rust](src/market.rs) caches the matrix during inversion, safeguards Broyden updates and checks the share residual.
2. **Recover costs and concentrate out 11 linear coefficients.** For $J_{jk}=\partial s_j/\partial p_k$ and same-firm indicator $H$, solve $\bigl(-H\odot J^\top\bigr)(p-c)=s$ separately by firm. [`curvature_eq_diagonal_sub_gram`](../../MathEconLibExamples/Econometrics/MixedLogitAutomobile.lean#L138) verifies how the firm blocks can reuse the conditional probabilities. At fixed GMM weight, whiten the moments and write their residual as $r=y-Ab$. The normal equations $A^\top r=0$ imply $d\lVert r\rVert^2=2r^\top dy$ along a differentiable path with fixed $A$. [`profile_derivative`](../../MathEconLibExamples/Econometrics/MixedLogitAutomobile.lean) explains why derivatives of the fitted linear coefficients cancel. [Rust](src/stats.rs) uses the profiled residual in the nonlinear gradient.
3. **Differentiate the equations.** The [adjoint calculation](src/engine.rs) reuses probabilities and ownership factors and solves with the analytical demand Jacobian. [`coupled_adjoint`](../../MathEconLibExamples/Econometrics/MixedLogitAutomobile.lean#L155) proves the gradient identity given the linearized equations and transpose solves. The approximate inverse used by the share solver stays out of this derivative. An independent [forward calculation](src/forward.rs) reconstructs probabilities, computes all 16 sensitivity columns and supplies the clustered sandwich standard errors.
4. **Test profit maximization separately.** A price first-order condition can hold even if a firm could earn more elsewhere. The [cost-exclusion theorem](../../MathEconLibExamples/Econometrics/MixedLogitCostExclusion.lean) gives a finite certificate against every constant product-cost vector under stated inequalities. The [diagnostic](Supply.md) verifies the input inequalities numerically for fixed demand primitives.

The Lean proofs concern real-valued identities and implications. The Rust and C implementations are separately written and numerically tested. The proofs do not certify floating-point error, convergence of the outer optimizer, empirical identification or run time.

## Timing and accuracy

| Two-step fit | Workers | Runs | Median seconds | Range in seconds | PyBLP median / fit median |
|---|---:|---:|---:|---:|---:|
| Archived PyBLP 1.3.0 | 1 | 3 | 110.297 | 107.234–110.740 | 1.0× |
| Native | 1 | 5 | 2.450 | 2.394–2.547 | 45.0× |
| Native | 4 | 5 | 0.855 | 0.790–0.872 | 129.0× |
| Native | 7 | 5 | 0.742 | 0.692–0.770 | 148.7× |

The one-worker comparison holds market parallelism fixed. The seven-worker comparison includes parallelism across years. Each native run starts a fresh process and the worker order rotates. All 15 native fits reproduced the optimizer trace and stored stage arrays byte for byte. The [median seven-worker run](results/median-run.txt) spent 0.397 s on inversion and pricing, 0.019 s profiling and 0.236 s on reverse derivatives. The balance includes forward derivatives, weighting, inference and optimization overhead.

The [native timer](src/fit.rs) and [PyBLP timer](reference/refit_reference.py) exclude compilation, parsing and initial design setup. They include the preliminary weight update, both GMM optimizations, demand inversion, ownership pricing, gradient evaluation, updated weights and clustered inference. Native timing also includes forward derivative checks at all three endpoints. Report writing, external comparisons, independent scalar share checks and the subsequent price search are separate. Optional diagnostics add about four seconds on either fitted endpoint.

[Raw native times](results/timings.csv) · [PyBLP runs 1](reference/timing1.json), [2](reference/timing2.json), [3](reference/timing3.json) · [Summary](results/summary.csv) · [Clean rebuild](results/rebuild.csv)

The timing ratios describe this machine and the archived PyBLP runs. The headline uses the first fully verified batch. A [preliminary batch](results/preliminary.csv) recorded a seven-worker median of 0.840 s before a missing extraction directory interrupted post-fit validation. A clean rebuild gave 0.705 s. A [second run from a clean checkout](results/checkout.csv) measured 0.855 s (128.9×) on seven workers and 2.814 s (39.2×) on one worker while Lean checks ran concurrently. The [individual checkout timings](results/checkout-times.csv) show the variation across fits.

Both implementations used one numerical-library thread on macOS 26.6.1. The reference used CPython 3.12.13, NumPy 2.5.5 and SciPy 1.18.1. The native executable used Rust 1.90.0, Apple Accelerate and the [standalone L-BFGS-B C implementation from SciPy 1.17.1](https://github.com/scipy/scipy/blob/v1.17.1/scipy/optimize/__lbfgsb.c).

| Supplied 200 draws | Native | PyBLP |
|---|---:|---:|
| Pilot objective | 837.30263994 | 837.30263994 |
| First-stage objective | 428.15578819 | 428.15578819 |
| Second-stage objective | 245.29400271 | 245.29399524 |
| Price coefficient | 96.24005108 | 96.24005398 |
| Objective and gradient calls by stage | 110, 74 | 103, 75 |
| Final max absolute projected gradient, unscaled | 1.66e-5 | 1.35e-6 |

**All 51 numerical comparisons passed** in the [recorded run](results/accuracy.csv). The largest absolute differences between independently fitted endpoints were below 6.01e-6 for coefficients, 5.55e-6 for costs and 1.60e-5 for clustered standard errors. The native final maximum absolute log-share error was 6.53e-13. Forward and reverse gradients agreed within 9.1e-13 at the pilot and two stage endpoints and within 1.28e-11 at the three clipped trial vectors.

To diagnose the 7.47e-6 difference in the final objectives, first use PyBLP's second-stage weight for both estimates. The difference falls to 6.31e-11. Next fix both the weight and nonlinear parameters and solve again. The difference is 5.02e-11, with a maximum gradient gap below 1.77e-9. The independently updated weights explain most of the original objective discrepancy. [Comparison code](src/assess.rs)

Both solvers stopped on relative objective reduction. A loading is on its lower bound, and the information matrix is ill-conditioned. Agreement on conventional standard errors is a computational check. Boundary inference, uniqueness of the optimum and accuracy under continuous mixing require separate arguments.

## Specification and controls

* The sample has 2,217 product-year observations, 20 annual US markets from 1971 through 1990, 999 clusters and 384 firm-years. Each year has 200 paired rows of draws, incomes and weights. Their supplied mass is 0.15407041388014 per year. Both implementations preserve it.
* The lower triangular $L$ has 15 free entries and nonnegative diagonal. The common coefficient satisfies $\alpha\ge0.001$. Demand regressors are a constant, horsepower divided by weight, air conditioning, miles per dollar and space. Supply regressors are a constant, log horsepower per weight, air conditioning, log miles per gallon, log space and trend. Included regressors plus 8 demand and 12 supply excluded instruments give 31 moments.
* The criterion is $n\bar g^\top W\bar g$. The pilot uses inverse block-diagonal instrument second moments. Subsequent updates use centered cluster sums. Both engines use the same [pilot and first optimization starts](src/starts.csv). Each second optimization starts at its own first-stage estimate. The log-cost floor is 0.001. All fitted costs exceed it.
* L-BFGS-B divides the objective by 100 and uses $\alpha/10$ as a coordinate. Memory is 25, with at most 45 line-search steps and 300 iterations. Relative objective tolerance is 1e-14 and projected gradient tolerance is 1e-9 in optimizer units. PyBLP uses SQUAREM with absolute tolerance 1e-12. Native inversion targets a maximum absolute log-share error of 9e-13.

## Run the benchmark

Use Apple Silicon with macOS, Rust, clang, Accelerate, curl and unzip. The original CSVs are obtained separately. The [build](build.sh) checks the SHA-256 digest of the downloaded C optimizer before compilation. The native fit and its archived-reference checks need no Python interpreter.

From this directory, set DATA to the folder containing blp_products.csv and blp_agents.csv from PyBLP 1.3.0. Use a fresh run directory.

~~~sh
DATA=/path/to/pyblp/data
RUN=$(mktemp -d)
bash bench.sh "$DATA" "$RUN/report" "$RUN/build"
cat "$RUN/report/summary.csv"
cat "$RUN/report/verified/accuracy.csv"
~~~

For one fit after building, run the executable directly. The third argument sets market workers. The fourth argument selects whether an inverse approximation carries over between evaluations.

~~~sh
VECLIB_MAXIMUM_THREADS=1 "$RUN/build/fit" "$DATA" "$RUN/one" 7 carry
~~~

For fresh PyBLP timings or the 4,096-draw input see [reference reproduction](reference/README.md). The [pricing experiment](Supply.md) uses the same saved endpoints. To check the two Lean modules and all five examples, run the following from the repository root with the pinned toolchain and Mathlib cache.

~~~sh
lake build MathEconLibTest.Econometrics.MixedLogitAutomobile
~~~
