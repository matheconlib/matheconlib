# From share inversion to a two-step BLP demand estimate

**The Rust solver implements the inversion formulas formalized in Lean.** With two taste types and a fixed trial dispersion, one number per market is enough to recover all the normalized product utilities. In this example that number is the log odds that a buyer who chose the outside option belongs to the positive type.

1. [Lean](../MathEconLibExamples/Econometrics/MixedLogitPosterior.lean#L143) proves that the equation for the odds has a unique positive root and that the resulting utilities reproduce the shares. The theorem allows any two positive type weights summing to one and requires strictly positive shares on a finite menu.
2. [Rust](mixed_logit_inverse.rs#L123) solves the equal-weight case in log odds with safeguarded Newton steps. It [recovers the utilities](mixed_logit_inverse.rs#L158) using Lean’s [decoder formula](../MathEconLibExamples/Econometrics/MixedLogitPosterior.lean#L63). [Rattle](build_mixed_logit_rattle.sh) compiles that same Rust source.
3. [Python](mixed_logit_gmm.py) calls the selected worker at each objective evaluation, profiles the linear coefficients, estimates the dispersion and reports market-clustered standard errors. The default worker runs [compiled Lean](../MathEconLibExamples/Econometrics/MixedLogitInversion.lean). PyBLP estimates the same model on the same arrays.

The Rust implementation was written separately. Lean proves the real-number formulas. The floating-point code and derivatives are tested numerically. The Rattle timing build uses `--unproved` and checks no proofs. See [what the checks cover](#how-to-read-the-checks).

The [higher-order FRAC example](MixedLogitFRAC.md) reuses this panel and the Rust worker. It shows which coefficients can be estimated by linear IV, solves the fourth-order approximation by comparing cubic roots and endpoints, and uses that solution to initialize full demand estimation.

The [automobile benchmark](automobile-blp/README.md) estimates demand and supply jointly in 20 US markets. It uses a full vector inversion with five correlated random coefficients and an income-dependent price term. The [mathematical guide](automobile-blp/Mathematics.md) derives its analytical gradient and shows which steps have checked Lean applications. The native Rust estimator runs both GMM steps and computes clustered standard errors. The [pricing diagnostic](automobile-blp/Supply.md) shows how to check a proposed price change under different integration rules and when deviations can rule out every constant marginal-cost vector.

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

The [driver](mixed_logit_gmm.py) compiles the [Lean numerical example](../MathEconLibExamples/Econometrics/MixedLogitInversion.lean) into a temporary directory. It keeps one panel in memory per worker. Each request sends a dispersion and returns 1,080 inside utilities and their derivatives. All three specialized solvers use the **same Python GMM driver**. PyBLP runs its own solver on the same arrays.

### Optional Rust and Rattle workers

Add `--rust` to the Python command to compile the [standalone worker](mixed_logit_inverse.rs) with `rustc --edition=2021 -O`. It has no crate dependencies. That same file can also be built with Rattle. On x86-64 Linux, use the [compiler and library at the tested revision](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md). Set the two paths below to the compiler executable and repository root. The [build script](build_mixed_logit_rattle.sh) uses `--unproved` for timing. **Rattle checks no proofs in this build.**

~~~sh
RATTLE=/path/to/rattle-executable
RATTLE_REPO=/path/to/rattle-repository
worker_dir=$(mktemp -d)
bash docs/build_mixed_logit_rattle.sh "$RATTLE" "$RATTLE_REPO" "$worker_dir/inverse"
for seed in 601 602 603; do
  python docs/mixed_logit_gmm.py --seed "$seed" --repeats 3 --rattle-worker "$worker_dir/inverse"
done
~~~

Supplying `--rattle-worker` also enables Rust. The driver executes the supplied file directly. Use an executable you built and trust. On other platforms the path can point to a wrapper forwarding binary standard input and output to the Linux process. The driver checks results and assumes the executable's provenance. Neither optional toolchain is required to build the Lean library.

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

* **Numerical agreement.** The script compares utilities, fitted shares, coefficients, clustered standard errors, moments, weights and scaled objectives. It checks each specialized worker’s analytic utility derivative by central differences at fixed shares and fails on clipping or unsuccessful optimization. It reports absolute errors. Very similar estimates are possible even when an instrument is weak.
* **Independent utility bounds.** The [interval checker](check_mixed_logit_inverse.py) verifies the full inverse at $\sigma=1$ and at each program's two fitted dispersions. It uses the supplied binary64 inside shares and an outside share equal to their exact complement. It checks signs and encloses the decoder with directed arithmetic. This relies on Python's integer and decimal arithmetic, including correctly rounded exponential and logarithm operations.
* **Scope.** The real-number proofs and these finite numerical checks have different roles. No proof covers the entire floating-point program. The checks at three dispersions do not supply a uniform error bound on the parameter space, certify the optimizer's global gap, or establish statistical identification or inferential validity. A zero share falls outside the finite-utility theorem.

## Local comparison with PyBLP

The median two-step fit took **9.39 ms with compiled Lean inversion, 2.34 ms with Rust, 27.76 ms with emulated Rattle and 1,629 ms with PyBLP**. These are demand estimates including inversion at every objective evaluation. Checking the exported utility vectors took roughly another 1.6 seconds for each implementation.

| Inversion worker or package | Fit 601 (ms) | Fit 602 (ms) | Fit 603 (ms) | Median fit (ms) | Median inversion (ms) | Median checks (s) |
|---|---:|---:|---:|---:|---:|---:|
| Lean | 8.23 | 9.39 | 10.32 | 9.39 | 0.482 | 1.599 |
| Rust | 2.34 | 2.34 | 2.91 | 2.34 | 0.092 | 1.602 |
| Rattle (emulated) | 27.76 | 25.18 | 29.06 | 27.76 | 1.731 | 1.545 |
| PyBLP | 1629.04 | 1568.18 | 1723.74 | 1629.04 | 77.177 | 1.558 |

**Do they estimate the same thing?** Each specialized run matched PyBLP at both stages on all three synthetic panels. The largest absolute differences across the 18 stage comparisons were below $7.9\times10^{-14}$ for coefficients, $2.4\times10^{-15}$ for clustered standard errors and $1.7\times10^{-12}$ for scaled objectives. For example, seed 601 gave a second-step dispersion of 1.04550 and a price coefficient of −1.10058 (clustered SE 0.01140). The independent checker bounded the maximum coordinate error of each of the 36 exported utility vectors by $1.52\times10^{-11}$ under the stated arithmetic assumptions.

**What does checking cost?** Each panel check covers the inverse at $\sigma=1$ and at the two fitted dispersions for that implementation. Adding the check time to the fit time within each panel and taking the median gives about 1.61 s for Lean, 1.61 s for Rust, 1.57 s for emulated Rattle and 3.24 s for PyBLP. These sums are illustrative. The checker runs independently and covers only those three inversions. Its cost can account for almost the entire runtime of a checked specialized estimate.

**Timing protocol.** On each panel, fixed-dispersion inversion and two-step estimation each receive a warm-up followed by three timed calls. The panel statistic is the median of those three calls. The last three columns take medians across panels, with one separately timed interval check per panel and implementation. Fits include both optimizations, the weight update and clustered standard errors. Inversion at $\sigma=1$ also returns derivatives in the specialized workers. PyBLP starts that call at simple-logit utilities. Times include request and response I/O with persistent workers. They exclude compilation, imports, process startup, data generation, panel loading and problem construction. Numerical library thread counts are set to one.

**Machine and methods.** I used an Apple M1, Lean 4.36.0, rustc 1.90.0, PyBLP 1.3.0, NumPy 2.5.5 and SciPy 1.18.1. Lean and Rust ran natively. The Rattle build used the same source as Rust and ran as Linux x86-64 code under QEMU 8.2.2 inside a local ARM64 Linux VM. Its timing includes the VM communication and emulation overhead. The specialized workers all use safeguarded Newton steps and a posterior mass tolerance of $2\times10^{-13}$. PyBLP uses SQUAREM with the same numeric tolerance on a different stopping criterion.

**Interpretation.** The result is evidence that a formalized reduction can be competitive inside an actual demand estimator. The reduction exploits exactly two taste types and batches all markets per call. PyBLP supports general integration and additional diagnostics. This comparison cannot isolate a language effect, establish a native Rattle speed ranking or predict performance with many integration nodes.

## References

- Andriy Norets and Satoru Takahashi (2013), [On the surjectivity of the mapping between utilities and choice probabilities](https://doi.org/10.3982/QE252), Theorem 1 and Corollary 1. The library treats the mixed-logit case.
- Steven Berry, James Levinsohn and Ariel Pakes (1995), [Automobile Prices in Market Equilibrium](https://pages.stern.nyu.edu/~wgreene/Econometrics/BLP.pdf), Section 5. This is a synthetic demand-side example of the estimation strategy.
- PyBLP documentation for [Problem.solve](https://pyblp.readthedocs.io/en/stable/_api/pyblp.Problem.solve.html) and [ProblemResults.compute_delta](https://pyblp.readthedocs.io/en/stable/_api/pyblp.ProblemResults.compute_delta.html).
