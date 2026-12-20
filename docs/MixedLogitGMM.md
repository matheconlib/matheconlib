# From share inversion to a two-step BLP demand estimate

The example asks whether a proved simplification of demand inversion can help inside a working estimator. For two taste types, **one scalar per market determines all the product utilities**. The compiled Lean program solves that scalar problem at every objective evaluation. A Python driver profiles the linear coefficients, estimates the dispersion and reports market-clustered standard errors. PyBLP estimates the same model on the same arrays.

## Run it

From the repository root, use the pinned Lean toolchain, Mathlib cache and a Python 3.12 virtual environment. Python dependencies are optional and only used by this comparison.

~~~sh
lake build MathEconLib.Choice.Stochastic.MixedLogit \
  MathEconLibExamples.Choice.Stochastic.MixedLogit \
  MathEconLibExamples.Econometrics.MixedLogitPosterior \
  MathEconLibExamples.Econometrics.MixedLogitGMM \
  MathEconLibExamples.Econometrics.MixedLogitInversion \
  MathEconLibTest.Choice.MixedLogitPublicImport
python3 -m venv .venv
. .venv/bin/activate
python -m pip install numpy==2.5.5 scipy==1.18.1 pyblp==1.3.0
for seed in 601 602 603; do
  python docs/mixed_logit_gmm.py --seed "$seed" --repeats 3
done
~~~

The [driver](mixed_logit_gmm.py) compiles the [Lean numerical example](../MathEconLibExamples/Econometrics/MixedLogitInversion.lean) into a temporary directory. One worker holds the panel in memory. Each request sends a dispersion and returns all 1,080 inside utilities and their derivatives. The estimator remains in Python so the two implementations can share the optimizer and data. There is no network access during estimation.

## What is recovered?

The [single-menu theorem](../MathEconLib/Choice/Stochastic/MixedLogit.lean) allows a general probability law and measurable real taste shifts. Holding this law, the shifts and the logit scale fixed, any strictly positive finite share vector has a unique common utility vector normalized at any one alternative. A [worked example](../MathEconLibExamples/Choice/Stochastic/MixedLogit.lean) recovers $\log 2$ from an observed product share of $16/21$. Conditional product probabilities are $2/3$ and $6/7$.

The key distinction for estimation is that **each trial dispersion has its own inverse**. Matching shares alone cannot choose the dispersion. That is the role of the instruments and the sample objective.

For each of 180 independent synthetic markets, six products compete with an outside option with utility and characteristic zero. Two equally likely tastes have utilities $\delta_j\pm\sigma x_j$ before the logit shocks. Let $\gamma$ be the posterior log odds of the positive type among outside buyers and let $L$ be the logistic CDF. Bayes' rule gives posterior probabilities $L(\gamma+2\sigma x_j)$, so adding up the mass of the positive type gives

$$
\sum_{j=0}^{6} s_j L(\gamma+2\sigma x_j)=1/2,\qquad
\delta_j=\log(s_j/s_0)+\sigma x_j+\log(1+e^\gamma)-\log(1+e^{\gamma+2\sigma x_j}).
$$

[The posterior lemmas](../MathEconLibExamples/Econometrics/MixedLogitPosterior.lean) prove strict monotonicity, existence and uniqueness of the positive odds root and correct decoding for any two positive type weights summing to one. Set $b_j=-\sigma x_j$, $c_j=\exp(2\sigma x_j)$ and $r=\exp\gamma$ in that file. A bracket $0<l\le r\le h$ with valid mass signs bounds every coordinate error of a decoder evaluated inside the bracket by $\log h-\log l$.

## From utility to estimation

The generated price depends on an excluded cost shifter and on unobserved quality. Conditional mean utility is $X\beta+\xi$ with $X=(1,x,p)$. The data generator uses $\beta=(0.4,0.85,-1.1)$ and $\sigma=1.05$. Eight instruments are functions of the characteristic and cost shifter, including a constant. Both programs receive these instruments directly, with no automatic augmentation. For $N=1080$ and $A=Z'X/N$ the driver evaluates

$$
b(\sigma)=Z'\delta(\sigma)/N,\quad
\widehat\beta_W(\sigma)=(A'WA)^{-1}A'Wb(\sigma),\quad
g=b-A\widehat\beta_W,\quad Q_N=N g'Wg.
$$

Each program starts at 0.75, uses L-BFGS-B on $[0,2.5]$ with analytic derivatives, and initializes step two at the first estimate. The initial weight is $(Z'Z/N)^{-1}$. The update inverts the covariance formed by summing centered product scores within markets and dividing the sum of cluster outer products by $N$. This weight stays fixed during step two. The example checks for interior solutions, uses full-rank linear systems and reports sandwich standard errors for the dispersion and three coefficients. It includes neither supply estimation nor an equilibrium price calculation.

The [GMM theorem](../MathEconLibExamples/Econometrics/MixedLogitGMM.lean) concerns the unscaled criterion $Q=g'Wg$. Include $1/N$ in each instrument entry. If utility error is uniformly bounded by $\varepsilon$, the maximum absolute instrument row sum is $A_z$, and exact and approximate moments are bounded by $B$, each moment error is at most $A_z\varepsilon$. For $K$ moments, exact weight entries bounded by $C$ and entrywise weight error at most $d$, the objective error is bounded by

$$
\eta=K^2(2 A_z\varepsilon BC+B^2d).
$$

A global $\tau$-approximate minimizer of the computed criterion then has exact excess criterion at most $\tau+2\eta$. The proof applies at both stages. The first uses $d=0$. At the second stage $d$ must cover the change in the first estimate as well as errors in residuals and matrix inversion. A poorly conditioned covariance can magnify even small input errors.

## How to read the checks

* **Numerical agreement.** The script compares utilities, fitted shares, coefficients, clustered standard errors, moments, weights and scaled objectives. It checks the analytic utility derivative by central differences at fixed shares and fails on clipping or unsuccessful optimization. It reports absolute errors. Very similar estimates are possible even when an instrument is weak.
* **Independent utility bounds.** The [interval checker](check_mixed_logit_inverse.py) verifies the full inverse at $\sigma=1$ and at each program's two fitted dispersions. It uses the supplied binary64 inside shares and an outside share equal to their exact complement. It checks signs and encloses the decoder with directed arithmetic. This relies on Python's integer and decimal arithmetic, including correctly rounded exponential and logarithm operations.
* **Scope.** The real-number proofs and these finite numerical checks have different roles. No proof covers the entire floating-point program. The checks at three dispersions do not supply a uniform error bound on the parameter space, certify the optimizer's global gap, or establish statistical identification or inferential validity. A zero share falls outside the finite-utility theorem.

## Local comparison with PyBLP

I ran the three seeds above on an Apple M1 with Lean 4.36.0, PyBLP 1.3.0, NumPy 2.5.5 and SciPy 1.18.1. Each row reports median milliseconds over three calls after one warm-up. The last two columns give **seconds** for one separate interval verification of all three exported utility vectors per estimator.

| Seed | Lean inversion (ms) | PyBLP inversion (ms) | Lean + Python fit (ms) | PyBLP fit (ms) | Check Lean outputs (s) | Check PyBLP outputs (s) |
|---:|---:|---:|---:|---:|---:|---:|
| 601 | 0.479 | 73.94 | 8.01 | 1541.28 | 1.563 | 1.516 |
| 602 | 0.504 | 76.95 | 8.45 | 1491.33 | 1.543 | 1.611 |
| 603 | 0.506 | 74.13 | 8.63 | 1591.68 | 1.447 | 1.451 |

The median panel fit took **8.45 ms with compiled Lean inversion and a Python GMM driver, versus 1.54 s in PyBLP**. Checking the specialized solver's three utility vectors took another 1.54 s in the median panel. The checks dominate the cost if run on every fit. Both estimators can use the same independent checker.

Across all six fitted stages the largest absolute differences were below $7.7\times10^{-14}$ for the coefficients, $2.4\times10^{-15}$ for clustered standard errors and $1.7\times10^{-12}$ for scaled objectives. All 18 separately checked inverse vectors had maximum coordinate error bounded by $1.52\times10^{-11}$ under the stated arithmetic assumptions. For example, seed 601 gave second-step dispersion 1.04550 and a price coefficient of -1.10058 (clustered SE 0.01140).

**Timing boundaries.** Both fits include inversion inside both optimization steps, the weight update and clustered standard errors. The separate fixed-dispersion call is at $\sigma=1$. Lean also returns derivatives in that call. PyBLP starts its fixed-dispersion inversion at simple-logit utilities. Times include communication with the running Lean worker. They exclude compilation, imports, problem setup, panel loading, generating data and independent checks. Numerical library thread counts are set to one. Each program uses its own convergence tests. The Lean posterior residual and PyBLP SQUAREM tolerance both use $2\times10^{-13}$ but measure different quantities.

**Interpretation.** Specialization matters. The Lean worker uses exactly two types and batches all markets in one call. PyBLP handles general integration and additional diagnostics. The timings compare these two implementations on synthetic panels with the specified optimizer settings. They do not isolate a programming-language effect or predict speed for a many-draw BLP application.

## References

- Andriy Norets and Satoru Takahashi (2013), [On the surjectivity of the mapping between utilities and choice probabilities](https://doi.org/10.3982/QE252), Theorem 1 and Corollary 1. The library treats the mixed-logit case.
- Steven Berry, James Levinsohn and Ariel Pakes (1995), [Automobile Prices in Market Equilibrium](https://pages.stern.nyu.edu/~wgreene/Econometrics/BLP.pdf), Section 5. This is a synthetic demand-side example of the estimation strategy.
- PyBLP documentation for [Problem.solve](https://pyblp.readthedocs.io/en/stable/_api/pyblp.Problem.solve.html) and [ProblemResults.compute_delta](https://pyblp.readthedocs.io/en/stable/_api/pyblp.ProblemResults.compute_delta.html).
