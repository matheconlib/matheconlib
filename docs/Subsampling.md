# Subsampling for a new statistic

## Design principle

**Prove the coverage argument once and let each application supply the
parts that change.** The pointwise subsampling theorem separates three questions.

1. Do the full-sample and block reference laws converge to the same limit,
   with a continuous CDF at the first crossing of the desired coverage level?
2. Does the sampling design control the fraction of ideal block scores
   strictly below each fixed threshold?
3. For every positive tolerance, does the fraction of reported scores that
   differ from their ideal values by more than that tolerance vanish in probability?

Suppose a data set contains 10,000 iid household observations. A researcher can
estimate the mean on the full sample and on 100 disjoint blocks of 100 households.
The [mean example](../MathEconLibExamples/Econometrics/SubsampleMean.lean#L99-L106)
proves asymptotic lower coverage for this procedure and for the procedure using
all $\binom{10000}{100}$ subsets. Switching designs changes only
the proof about block counts. Lean reuses the same central limit theorem,
centering argument and coverage theorem. The two designs can still yield
different critical values and precision in finite samples.

The general results live in `MathEconLib.Statistics.Subsampling`. The
[Romano–Shaikh and CHT application](RomanoShaikh.md) uses this library to
protect an entire identified set. A scalar estimator can use it directly.

## Where to start

Start with [`mean_interval_coverage_of_pos`](../MathEconLibExamples/Econometrics/SubsampleMean.lean#L110-L121)
and [`mean_partition_coverage`](../MathEconLibExamples/Econometrics/SubsampleMean.lean#L64-L80).
Both reuse [`mean_root_weak`](../MathEconLibExamples/Econometrics/SubsampleMean.lean). Both proofs lead to
[`centered_coverage_of_counts`](../MathEconLib/Statistics/Subsampling/Centered.lean).
Switching to disjoint blocks changes the array of estimates and replaces
[`controlsCounts_iid`](../MathEconLib/Statistics/Subsampling/Asymptotic.lean)
with [`partition_counts`](../MathEconLib/Statistics/Subsampling/Partition.lean#L49-L74).
The shared lemmas `centered_approximates` and `centered_coverage_of_counts`
take block growth $b_n\to\infty$ directly. The design-specific interval
wrappers retain `BlockRate`: fit and the vanishing sampling fraction supply
their nonempty arrays and count bounds.

Keep the two vanishing fractions distinct. The sampling fraction $b_n/n$ in
[`BlockRate`](../MathEconLib/Statistics/Subsampling/Asymptotic.lean)
makes the effective block count diverge. For square-root scaling it also makes
the centering perturbation negligible.
The error fraction in [`Approximates`](../MathEconLib/Statistics/Subsampling/Transfer.lean#L31-L35)
counts scores whose absolute error exceeds a fixed tolerance. It must vanish
in probability. [`centered_approximates`](../MathEconLib/Statistics/Subsampling/Centered.lean)
proves this for either block array using tightness and the scale ratio.

The proof uses this condition in
[`transfer`](../MathEconLib/Statistics/Subsampling/Transfer.lean#L70-L85).
It chooses a positive tolerance from the gap between two thresholds, bounds the
probability of an excessive error fraction, and passes that bound to
[`quantile_bound_of_approx`](../MathEconLib/Statistics/Subsampling/QuantileBound.lean#L85-L106).
The finite-sample bound adds this probability to the error from estimating the ideal block counts.

```mermaid
flowchart TD
    Q["Finite empirical quantiles"] --> T["Coverage transfer"]
    D["Counts for the chosen design"] --> T
    A["Approximation of ideal scores"] --> T
    T --> C["Centered confidence intervals"]
    C --> M["Mean via the iid CLT"]
    T --> R["Pointwise calibration of an exact root"]
    Q --> U["Uniform calibration by CDF comparison"]
    D --> U
```

For a new estimator, start with its limiting law. If a nuisance estimate uses
the full sample, also check how it changes the block scores.

## Constructing an interval

Write $\hat\theta_n$ for the full estimate and $\hat\theta_{b,j}$ for the
estimate on block $j$. Choose a coverage level $0<p<1$ and a positive scale
$a_n$. For each block compute

$$
Z_{n,j}=a_b |\hat\theta_{b,j}-\hat\theta_n|,\qquad
r_n=\frac{\operatorname{quantile}_p(Z_{n,\cdot})}{a_n}.
$$

Report $[\hat\theta_n-r_n,\hat\theta_n+r_n]$. The empirical quantile is the
smallest value at which the empirical CDF reaches $p$. In particular, 95%
coverage uses $p=0.95$. The proof bounds the probability of a strict exceedance,
so equality at the cutoff counts toward coverage.

1. Package the iid observations as a [`Sample`](../MathEconLib/Statistics/Subsampling/Calibration.lean).
   Each observation may itself be an entire cluster. For example, the observations
   could be independent household histories with arbitrary within-household
   dependence. Subsample households as units.
2. Supply a measurable estimator for each sample size. For the all-subsets
   or partition wrapper, supply a [`BlockRate`](../MathEconLib/Statistics/Subsampling/Asymptotic.lean).
   This requires $b_n\le n$, $b_n\to\infty$ and $b_n/n\to0$. The library proves
   `sqrt_blockRate` for $b_n=\lfloor\sqrt n\rfloor$.
3. Establish the weak limit of $a_n|\hat\theta_n-\theta|$, continuity of the
   limit CDF at its first $p$-crossing, eventual positivity of the scales,
   and $a_{b_n}/a_n\to0$. The [crossing lemma](../MathEconLib/Statistics/Subsampling/Continuous.lean)
   handles every interior level for a distribution with zero singleton masses.
   The [Gaussian specialization](../MathEconLib/Statistics/Subsampling/Gaussian.lean)
   handles square-root scaling and a nondegenerate absolute Gaussian limit.
4. Apply the theorem for the desired design. A new finite-array design can
   apply `centered_miss_of_counts` using block growth, eventual nonemptiness
   and its own `ControlsCounts` proof, together with the limit and scale
   conditions above.

| Design | Block evaluations | Lean theorem |
| --- | ---: | --- |
| All subsets of size $b$, in original sample order | $\binom nb$ | [`centered_interval_coverage`](../MathEconLib/Statistics/Subsampling/Centered.lean) |
| Consecutive complete blocks of size $b$ | $\lfloor n/b\rfloor$ | [`partition_interval_coverage`](../MathEconLib/Statistics/Subsampling/PartitionInterval.lean) |
| Another finite array of block estimates from an iid sample | Size of the array | [`centered_miss_of_counts`](../MathEconLib/Statistics/Subsampling/Centered.lean) |

For arbitrary block estimates, `centered_miss_of_counts` bounds the outer
probability of a miss by $1-p+\varepsilon$ eventually. This also bounds inner
coverage from below without requiring measurable block estimates. The retained
`centered_coverage_of_counts` gives a lower bound on outer coverage; that bound
alone is an ordinary coverage guarantee only when the coverage event is measurable.

The partition discards the final incomplete block when estimating the cutoff.
The full estimate still uses every observation. For either of the first two
designs, Lean proves measurability of the radius when a block fits and the
estimator is measurable.

For the population mean, `mean_interval_coverage_of_pos` and
`mean_partition_coverage` derive all limit conditions from iid sampling,
a finite second moment and positive variance. The
[regression check](../MathEconLibTest/Econometrics/Subsampling.lean) instantiates
both at 95% using the same block schedule. The
[fair-coin example](../MathEconLibExamples/Econometrics/FairCoinSubsampling.lean)
constructs independent fair ±1 draws, proves the moment and variance premises,
and applies both coverage theorems. Its construction was supplied by
[jingyuanli-hk](https://github.com/matheconlib/matheconlib/pull/748#pullrequestreview-6518300992).
The conclusion for each design is

$$
\liminf_{n\to\infty}\Pr\{|\hat\theta_n-\theta|\le r_n\}\ge p.
$$

The two inequalities concern each design separately. They do not establish
simultaneous coverage of both intervals, exact finite-sample size, or validity
after selecting the shorter interval.

## What another proof can reuse

The proof separates three questions. A client can replace any one of the
answers without changing the others.

**Which statistic has a limiting law?** The [transfer theorem](../MathEconLib/Statistics/Subsampling/Transfer.lean)
takes a measurable target $U_n$, a finite array of ideal scores $Y_{n,j}$
and the scores $Z_{n,j}$ used in the reported cutoff. The full-sample law
and the reference law for the blocks must converge to the same limit.
The index type may depend on $n$ and must eventually be nonempty. The theorem
bounds the outer probability of a miss, which agrees with probability for a
measurable event. It imposes no iid premise itself.

**Why do block counts concentrate?** For any fixed $c$ let
$G_Y^<(c)$ be the fraction of ideal scores strictly below $c$.
`ControlsCounts` requires that if the reference probability of $(-\infty,c)$
eventually lies below $t$ by a fixed positive margin, then
$\Pr\{G_Y^<(c)\ge t\}\to0$. A new design only needs this one-sided bound at
fixed thresholds.

- [`controlsCounts_iid`](../MathEconLib/Statistics/Subsampling/Asymptotic.lean)
  averages disjoint rows over permutations to treat all overlapping subsets.
- [`partition_counts`](../MathEconLib/Statistics/Subsampling/Partition.lean)
  derives the marginal law and pairwise independence of consecutive complete
  blocks from the iid sample.
- [`controlsCounts_of_sparse`](../MathEconLib/Statistics/Subsampling/Sparse.lean)
  permits dependence on a specified set of ordered pairs. Off that set, the
  ideal scores must be pairwise independent. If the fraction of designated
  pairs is $\rho_n$, the one-threshold error bound at gap $\delta>0$ is
  $\rho_n/\delta^2$. The proof requires measurable scores, the stated marginal
  CDF upper bound and $\rho_n\to0$. The diagonal counts as potentially dependent.
  This route does not cover arbitrary time-series dependence.

**How accurate must the reported scores be?** For any tolerance $a>0$, define
$D_n(a)$ as the fraction of blocks with $|Y_{n,j}-Z_{n,j}|>a$.
`Approximates` asks that $D_n(a)\to0$ in probability for every fixed $a>0$.
A few individual errors may be arbitrarily large. The
[finite-sample bound](../MathEconLib/Statistics/Subsampling/QuantileBound.lean)
uses the pathwise inequality

$$
G_Z^<(c) \le G_Y^<(c+a)+D_n(a).
$$

If $\Pr\{U_n\le c\}\ge p-\eta$, then for $\gamma>0$ the probability of a miss
is bounded by

$$
1-p+\eta
+\Pr\{G_Y^<(c+a)\ge p-\gamma\}
+\Pr\{D_n(a)\ge\gamma\}.
$$

For a centered interval, the ideal score uses the unknown $\theta$ in place
of $\hat\theta_n$. The reverse triangle inequality gives the common bound

$$
|Y_{n,j}-Z_{n,j}|
\le \frac{a_b}{a_n}\,a_n|\hat\theta_n-\theta|.
$$

The full-sample root is tight, so the vanishing scale ratio controls even
the largest centering error. A different plug-in procedure can instead
prove the weaker fraction condition. [Empirical quantile continuity](../MathEconLib/Statistics/EmpiricalQuantileContinuity.lean)
also gives a deterministic 1-Lipschitz bound under uniform score perturbations.

## Sources and scope

The centered intervals adapt the subsampling method of Dimitris N. Politis and
Joseph P. Romano (1994), *Large Sample Confidence Regions Based on Subsamples
under Minimal Assumptions*, Annals of Statistics **22**(4), 2031–2050,
[DOI: 10.1214/aos/1176325770](https://doi.org/10.1214/aos/1176325770).
Here the all-subsets result uses iid observations and real absolute-error roots;
count control supplies the bridge to other designs. The conclusions prove
asymptotic lower coverage, at least $p$, rather than convergence to $p$.
Studentization and the source's dependent-data results are outside this development.

`uniform_calibration` corresponds to the upper-quantile direction of Joseph P.
Romano and Azeem M. Shaikh (2012), *On the Uniform Asymptotic Validity of
Subsampling and the Bootstrap*, Annals of Statistics **40**(6), 2798–2822,
[Theorem 2.1(i), DOI: 10.1214/12-AOS1051](https://doi.org/10.1214/12-AOS1051).
It uses an epsilon–delta formulation: for each error tolerance a common CDF gap
and eventual sample-size threshold suffice for every law and root satisfying
the one-sided CDF comparison. Clients must establish that comparison uniformly
for their family. The opposite-tail and two-sided root-quantile conclusions,
bootstrap results, and uniform estimated-root extension (Theorem 2.2) are omitted.

The feasible-score argument gives pointwise lower coverage at a continuous
first crossing. The [uniform all-subsets theorem](../MathEconLib/Statistics/Subsampling/Asymptotic.lean)
uses a separate one-sided comparison of the two finite-sample CDFs and can
handle atoms. Applying it to estimated scores requires a separate justification.
Randomly sampled subsets, bootstrap resampling, selected block sizes and new
dependence structures each need verification of their own assumptions.

## Checks

Run both clients and the public import check from the repository root.

```sh
lake build +MathEconLibTest.Econometrics.Subsampling \
  +MathEconLibTest.Econometrics.SubsamplingPublicImport \
  +MathEconLibTest.Econometrics.RomanoShaikh
```
