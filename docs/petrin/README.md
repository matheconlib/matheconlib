# Petrin demand, pricing and inference

[Equations and proof scope](METHODS.md) · [Persistent workers](#persistent-workers-in-rust) · [Unified.6 comparison](results/paired.csv) · [Seven common points](results/seven.csv) · [All 38 estimates](results/estimates.csv) · [Survey predictions](results/survey.csv)

This example fits a differentiated-products demand system, multiproduct Bertrand pricing and ten Consumer Expenditure Survey ratios by two-step GMM. The specification follows [Mirlind Mustafa’s benchmark](https://github.com/mmecon/pyblp_unified/blob/bc502587a6c1b74143aa57128aedabafc6f31fe2/benchmarks/petrin.py) and the [PyBLP Petrin tutorial](https://pyblp.readthedocs.io/en/stable/_notebooks/tutorial/petrin.html). It uses 2,407 products, 13 annual markets, 13,000 fixed draws, 898 product clusters and 29,125 survey observations. The 73 moments determine a criterion over 13 nonlinear and 25 profiled linear coefficients. Petrin (2002) used a different integration rule. This benchmark ends at estimation and pricing inference.

## Why market shares help

Matching every product share fixes the mass of buyers in each vehicle class. The composition of those buyers can still change. Eight survey moments therefore have fixed denominators along the inversion path. Two more condition on income groups including nonbuyers. We can combine their contributions before one demand adjoint solve per market, including the effect of firms’ pricing responses. Each firm also needs one pricing adjoint. The full forward Jacobian remains available for inference.

Mirlind made this a reproducible collaboration. His [survey example in #956](https://github.com/matheconlib/matheconlib/pull/956) checked all 130 survey derivatives and proposed combining the survey, demand and supply gradients. He implemented the combined adjoint in [Unified.6](https://github.com/mmecon/pyblp_unified/tree/bc502587a6c1b74143aa57128aedabafc6f31fe2), kept markets on their workers across passes, and published [traces and tests](https://github.com/matheconlib/matheconlib/pull/959#issuecomment-7928322505) that let us compare gradients before the optimizers diverge.

## Persistent workers in Rust

**Persistent workers won 11 of 14 paired fits.** The median fell from 3.534 to 3.128 seconds, an 11.5% reduction. Only six of the 14 new fits finished in under three seconds. The slowest took 6.091 seconds. The three-second target remains open.

| Seven workers for each solver | Earlier Rust median | Persistent Rust median | Earlier under 3 s | Persistent under 3 s |
|---|---:|---:|---:|---:|
| [First series](results/workers.csv) | 2.986 s | 2.627 s | 4/7 | 5/7 |
| [Repeat series](results/workers_repeat.csv) | 3.860 s | 3.271 s | 0/7 | 1/7 |
| **All pairs** | **3.534 s** | **3.128 s** | **4/14** | **6/14** |

We chose seven workers after exploratory runs at several counts. Both series ran on one Apple M1 with 16 GB of RAM, macOS 26.6.1, Rust 1.90 and single-threaded Accelerate per worker. Each pair compared [the previous Rust implementation](https://github.com/matheconlib/matheconlib/pull/959/commits/3debf748983c124ca3d96f4dc796520d3fe2db9c) with the persistent version in fresh processes. Each series alternated which ran first. The change includes parallel survey accumulation and job scheduling, so the comparison measures their combined effect with thread reuse.

The median of the 14 within-pair time ratios was **1.13×**. Mean times were 3.663 and 3.384 seconds respectively. In the first series the new solver had a higher mean despite a lower median. We kept every run. Timings on this shared laptop varied substantially, and the measurements cannot identify why individual runs slowed down.

The clock includes worker startup and shutdown, pilot weights, both BFGS optimizations, both diagnostic Hessians, weighting updates and clustered inference for all 38 parameters. It excludes compilation, data loading, design construction, file output and the separate post-fit analysis of individual products.

Each series started with a fresh serial Rust fit. All 28 timed fits matched their serial reference byte for byte on five files. We removed only elapsed time from the three stage files, retaining optimization counts, estimates, moments, gradients, Hessians, covariances and standard errors. We also compared the complete product table and all 451,525 price derivatives. Both serial references agreed. The final objective was 182.719526404442 and the largest absolute gradient component was $4.353098\times10^{-5}$.

The separate post-fit calculation reproduced all 2,407 product rows and checked 31,291 elasticity derivatives. The seven-worker rerun of the seven-point test reproduced the numerical discrepancies reported below. We reused the saved stock PyBLP and Unified.4 estimates for the cross-package checks. The earlier package timings below refer to their own runs.

[The worker module](src/workers.rs) knows only indexed jobs, ordered results and a global calculation between two passes. [The estimator](src/petrin.rs) supplies the economic model. The same worker keeps the local state for a market until the reverse calculation finishes. It discards that state after each trial. [The methods](METHODS.md#9-one-worker-pool-two-ordered-passes) explain why pooling survey counts before differentiation is essential.

## Earlier matched six-worker fits

Five alternating pairs ran on one Apple M1 with 16 GB RAM. Every fit started in a fresh process with a single numerical library thread per worker. The table gives complete fit times in seconds. Each [raw pair](results/paired.csv) records both GMM stages and repeats the same whole-fit time on each stage row.

| Implementation | Pair 1 | Pair 2 | Pair 3 | Pair 4 | Pair 5 | Median |
|---|---:|---:|---:|---:|---:|---:|
| Rust adjoint | 5.13 | 4.04 | 2.83 | 3.09 | 3.32 | **3.32** |
| Unified.6 adjoint | 17.03 | 17.55 | 16.84 | 11.32 | 10.68 | **16.84** |

The ratio of medians was **5.07×** on this machine. Wall times varied materially. [Mirlind’s 9.33 s median](https://github.com/mmecon/pyblp_unified/blob/bc502587a6c1b74143aa57128aedabafc6f31fe2/benchmarks/petrin-parallel.md) comes from a different M1 Pro and is excluded from this ratio. This comparison predates the Rust worker pool.

- Timers include worker startup and shutdown, the pilot weighting update, both optimizations, both diagnostic Hessians, weighting updates and clustered inference. They exclude compilation, data loading and design construction, output files and post-fit product analysis. The pricing equations enter every trial.
- All ten fits took 48 and 24 BFGS iterations with 55 and 31 reported evaluations. Starts, data hashes, instruments, draws, targets, weight specification and gradient tolerance (10⁻⁴) agree. Each implementation reproduced its own saved numerical results across all five trials.
- The final objective was 182.719526404 in Rust and 182.719525738 in Unified.6. Maximum absolute differences were below 3.49 × 10⁻⁶ for coefficients, 5.38 × 10⁻⁷ for clustered standard errors, and 1.12 × 10⁻⁸ for survey residuals.
- Unified.6 uses six processes and SQUAREM at 10⁻¹³. Rust uses six threads, batched linear algebra, and a safeguarded inverse Broyden update with contraction and Newton fallbacks. It targets 5 × 10⁻¹⁴ in log shares and allows termination below 2 × 10⁻¹³ if descent fails. The comparison measures all these implementation choices together.

## Checking the seven gradients

We used [Mirlind’s seven nonlinear parameter vectors and second-stage weight](https://github.com/mmecon/pyblp_unified/blob/bc502587a6c1b74143aa57128aedabafc6f31fe2/benchmarks/petrin-959/work-gradient.npz). Each point starts with logit mean utilities, inverts shares and recovers marginal costs afresh. [All 91 gradient components](results/seven.csv) are shown alongside the archived forward and adjoint outputs. Single-call times there are descriptive. The upstream archive comes from another machine.

The maximum objective discrepancy was 9.25 × 10⁻¹⁰ or less. The largest raw gradient difference against the archive was **3.73 × 10⁻⁵**, above Unified’s internal forward-versus-adjoint tolerance. Rust's own adjoint and forward calculations agreed within 6.02 × 10⁻¹⁰. The archive comparison uses an explicit 5 × 10⁻⁵ regression threshold set after observing this difference.

The [local decomposition](results/profile_check.csv) replays Unified.6 on the same Mac. The largest local gradient gap was 3.28 × 10⁻⁵ or less. Evaluating the Rust moment Jacobian with Unified.6's moment vector and the common weight reduced it below **3.50 × 10⁻⁸**. Accounting for the difference in the 25 fitted linear coefficients alone left at most 5.31 × 10⁻⁸. The [derivation](METHODS.md#8-comparing-two-profiled-gradients) distinguishes differences in fitted moments from differences in the derivative formula. This diagnostic leaves every independent fit unchanged.

## Earlier stock and Unified.4 checks

[Original timing records](results/timings.csv) cover the same model on the same laptop with the earlier [Unified.4 forward solver](https://github.com/mmecon/pyblp_unified/blob/6c250494e10d57d15b3abe13a3141ce9a233f605/benchmarks/petrin.py). Rust and single-worker Unified.4 use medians of three runs. Each stock entry and four-worker Unified.4 use one run. Other work ran during parts of these earlier tests.

| Workers | Rust | Stock PyBLP 1.3.0 | Unified.4 |
|---|---:|---:|---:|
| 1 | 7.31 s | 556.48 s | 27.14 s |
| 4 | 3.54 s | 435.37 s | 19.98 s |

Against stock, the [maximum absolute gaps](results/discrepancies.csv) were below 4.43 × 10⁻⁶ for coefficients and 7.63 × 10⁻⁷ for clustered standard errors. At common nonlinear parameters and weights the 451,525 own- and cross-price derivatives agreed within 5.69 × 10⁻¹⁷. The [diagnostic Hessian](results/comparison.txt) was sensitive to finite-difference steps. All three minimum eigenvalues were near 0.394 at a common point with a central half-step of 10⁻⁴. The [joint covariance](results/covariance.csv) instead uses the analytical moment Jacobian.

The median own-price elasticity was −4.477 and the median price-cost margin was 24.34%, weighting each product-year equally. The fitted mean family size of minivan buyers was 3.872 against a target of 3.86. Product-level delta-method standard errors condition on observed prices, shares, ownership and draws. [Central perturbations](results/derived.log) checked 31,291 elasticity derivatives. The [other numerical checks](results/audit.log) include share inversion, pricing and conditioning.

## Reproduction

Run from `docs/petrin`. The Rust fit needs only the three [Petrin CSV files](https://pyblp.readthedocs.io/en/stable/_api/pyblp.data.html) and Apple's Accelerate framework. We tested Rust 1.90 on macOS. Python calls the comparison packages and reads arrays. Node generates an optional offline report for the earlier stock comparison. No raw data, virtual environments, binaries or large intermediate matrices are committed.

### Reproduce the worker comparison

With `PETRIN_DATA` set to the CSV directory, run the paired comparison twice from this folder.

```bash
bash reference/workers.sh
WORKER_TIMINGS=results/workers_repeat.csv bash reference/workers.sh
```

The script verifies the input hashes and builds the earlier solver from Git commit `3debf748983c124ca3d96f4dc796520d3fe2db9c`, which must be present locally. It builds the current solver with the same native flags, runs one serial reference fit, then runs seven pairs in alternating order. It prints the directory of retained outputs and writes `results/workers.csv` unless `WORKER_TIMINGS` supplies another path. Set `WORKERS` and `N_PAIRS` to change the defaults of seven each. Run it separately from builds and other benchmarks.

### Set up the reference and data

```bash
mkdir -p .local
python3.12 -m venv .local/ref
export PY="$PWD/.local/ref/bin/python"
"$PY" -m pip install -r reference/packages.txt
export PETRIN_DATA=$("$PY" -c 'from pathlib import Path; import pyblp; print(Path(pyblp.data.PETRIN_PRODUCTS_LOCATION).parent)')
export UNIFIED6_REPO="$PWD/.local/unified6"
git clone https://github.com/mmecon/pyblp_unified.git "$UNIFIED6_REPO"
git -C "$UNIFIED6_REPO" checkout --detach bc502587a6c1b74143aa57128aedabafc6f31fe2
```

### Compare the adjoints

```bash
bash reference/seven.sh
bash reference/paired.sh
```

The first command tests the seven points and the common-moment calculation. The archived table uses one Rust worker. Set `PETRIN_WORKERS=7` to exercise the parallel adapter. The second runs five pairs, alternating order. Run the timing script by itself. It prints the directory of the raw trials and writes `results/paired.csv`. The scripts regenerate tracked result tables. Use a clean worktree to preserve the published measurements.

### Native fits and the earlier stock comparison

Only `PETRIN_DATA` is needed for the first two commands. They run native tests, one- and four-worker fits, a forward-gradient comparison and post-fit inference. The product table is generated at `results/pricing_inference.csv`.

```bash
bash run_native.sh
bash price_inference.sh
export UNIFIED_REPO="$PWD/.local/unified_repo"
git -C "$UNIFIED6_REPO" worktree add --detach "$UNIFIED_REPO" 6c250494e10d57d15b3abe13a3141ce9a233f605
bash reference/run_comparators.sh
bash reference/four.sh
bash reference/check.sh
node reference/dashboard.mjs
```

### Lean checks and implementation map

From the repository root, `lake build MathEconLibTest.Econometrics.PetrinFull` builds [five exact examples](../../MathEconLibTest/Econometrics/PetrinFull.lean) and the five modules they exercise. [The methods](METHODS.md#7-formal-coverage) describe the 44 economic theorems on derivatives, invertibility and finite covariance identities. Four further [ordered reduction theorems](../../MathEconLibExamples/Econometrics/OrderedMarketReduction.lean) explain why the order in which workers finish may vary while the result stays fixed, assuming complete and correct indexed replies. The economic proofs assume differentiable solution paths where stated and leave floating-point execution, identification, global optimality and statistical coverage outside their scope.

[Linear algebra](src/dense.rs), [BFGS](src/bfgs.rs) and [GMM](src/gmm.rs) are reusable. [Market inversion](src/market.rs), [pricing](src/prices.rs) and [adjoints](src/adjoint.rs) implement the model with a specialized loading pattern and survey shortcuts. [The adapter](src/petrin.rs) assembles the data and moments. [Post-fit inference](src/derived.rs) and [diagnostics](src/audit.rs) are separate from [the optimizer driver](src/main.rs).
