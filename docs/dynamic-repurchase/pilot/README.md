# Seven points for repeat purchases with fitted expectations

This is a numerical companion to the [conditional Bellman adjoint in MathEconLib #966](https://github.com/matheconlib/matheconlib/pull/966). It extends the [synthetic panel from #957](../README.md) to check a profiled objective, the inferred utilities, the path of holdings and the transition derivative together. The calculation uses fitted AR(1) expectations. The separate Bayesian learning example remains in the parent directory.

## Run locally

Start in the parent directory containing `check.py`. Use Python 3.10+ and NumPy. Rust timings use only the standard library. Choose new output paths for repeat runs. All source data are synthetic.

```sh
python check.py
python pilot/common.py new-points
python pilot/adjoint.py new-adjoint
rustc --edition=2021 -O -Dwarnings pilot/workers.rs -o compare
python pilot/profile_workers.py ./compare new-points new-profile --rounds 12
```

With [PyBLP Unified.8](https://github.com/mmecon/pyblp_unified/tree/4a008d07b61431b1bc72f7535aafc771f96718a1) installed, use `python pilot/common.py new-unified --unified` for the additional comparison with the package’s joint solver. The package is optional for the other checks.

## Fixed inputs

The four years each have three products and the same four persistent, equally weighted types. The discount factor is 0.4. At each iteration, refit the slope with bounds ±0.95, intercept and innovation scale. Update the ten-point grid, use five normal quadrature nodes and interpolate linearly. Clamp below the grid and extend the last interval above it. Start from zero holding values and log odds of the market purchase rate. Update inclusive values and conditional values with relaxation 0.65. The largest undamped change must be below 10⁻¹². Mean utilities follow from the observed sales equation as in the [joint update](../README.md) adapted from [Fukasawa (2025), §6.2.2](https://arxiv.org/abs/2404.04494v5).

[Inputs](measured/input.txt) list prices, qualities, taste nodes, type weights, observed sales shares, quadrature nodes and weights, the 12 × 5 instrument matrix, and the seven (σ, price coefficient) pairs, one block per line in row-major order. Types and points are numbered from zero. The instrument matrix contains three seeded draws, a constant and quality. Concentrate the constant and quality coefficients by weighted least squares on moments. For residuals ξ, use m = Zᵀξ/12, W = (ZᵀZ/12)⁻¹ and Q = 12 mᵀWm.

Each `point-i.txt` stores 12 mean utilities, 12 shares, 4 × 4 inclusive values, 4 × 4 purchase probabilities and 4 × 4 × 13 incoming holding masses in row-major order. Holding zero denotes no incumbent. Each of the 12 products adds a possible incumbent. The distribution for every type must sum to its original integration weight.

## Check the derivative

[adjoint.py](adjoint.py) differentiates the fitted transition, moving interpolation endpoints, implicit mean utilities and the distribution of holdings. For each type and incumbent, it solves the conditional Bellman system on ten grid points. Eliminating these values leaves 12 share equations and 16 inclusive-value equations. A transpose solve for this system supplies the objective weights. The conditional adjoint then uses the same weights for the dispersion and price directions. A separate forward calculation checks the resulting gradient. This is a numerical implementation of the coupled calculation, beyond the conditional result in the Lean draft.

At the baseline, the four raw slopes are −0.438742, −0.833272, −1.023725 and −1.048470. At point 5 (0.20, −1.50), type 1 also hits the lower cap. Across the 28 point/type combinations there are 13 interior and 15 clipped cases. Only the fitted slope derivative vanishes mechanically when the cap binds. The intercept, scale and grid can still move.

| Comparison across seven points | Maximum absolute difference |
| --- | ---: |
| Unified.8 vs NumPy, shares | 3.32 × 10⁻¹⁵ |
| Unified.8 vs NumPy, holdings | 2.12 × 10⁻¹⁴ |
| Unified.8 vs NumPy, gradient at step 10⁻⁵ | 7.07 × 10⁻⁸ |
| Rust vs NumPy, gradient at step 10⁻⁵ | 1.43 × 10⁻¹¹ |
| Coupled adjoint vs central differences at step 10⁻⁵ | 6.62 × 10⁻⁸ |
| Coupled adjoint vs central differences on the same interpolation intervals | 1.47 × 10⁻¹⁰ |

The largest discrepancy at the fixed step occurs at **point 3 (0.30, −1.20)**. For type 2 a quadrature forecast changes interpolation intervals in the grid transition in both directions. Its slope remains capped. The checker retains the original comparison, then halves the perturbation until both sides keep the center's slope, grid and interpolation choices. At that point this took four halvings, to 6.25 × 10⁻⁷. Direction 0 denotes σ and direction 1 the price coefficient. This checks local derivatives at smooth points. It gives no two-sided derivative at a kink.

See the [independent and package results](measured/reference.csv), [Rust comparisons](measured/rust/rust-checks.csv), [objective derivatives](measured/adjoint/objective.csv) and [per-type derivative checks](measured/adjoint/by-type.csv). The discounted absolute row sums are point diagnostics.

## Which parallel work pays off?

A batch has seven centers and four central-difference perturbations per center. All 35 solves start cold. Twelve rounds cover all six execution orders twice on one Apple M1 Pro with rustc 1.100.1. The clock includes thread startup, shutdown and collecting the ordered results. It excludes process startup, file I/O, Python GMM arithmetic and validation. These are batch times for a small example. They exclude optimization and inference.

| Rust schedule | Median for 35 solves | Range |
| --- | ---: | ---: |
| Serial | 30.56 ms | 30.38–30.73 ms |
| Four persistent workers, dispatch expectations by type each iteration | 74.66 ms | 73.70–82.48 ms |
| Four workers, dispatch complete independent solves | 8.30 ms | 8.09–8.56 ms |

The second parallel schedule processed the batch **3.68× as fast as serial**. The first paid a synchronization cost on every iteration for only four types. All 1,260 solves matched the corresponding serial outputs bit for bit after round-tripping the numerical fields, including residuals and iteration counts. This check is specific to one build and machine.

At the seven centers the serial median was 871 µs per solve. Component medians were 238 µs for refitting and expectations, 427 µs for the Bellman update, 151 µs for inversion and 32 µs for holdings. By type, the median expectations time including communication rose to 1,452 µs. Component medians need not sum to elapsed time. The [batch log](measured/rust/batches.csv) and [per-solve timings](measured/rust/profile.csv) record nanoseconds.

## Policy iteration and Newton–Krylov

[policy.py](policy.py) runs two comparisons on the same seven centers, starting the value arrays at zero. Run this from the same directory as before. Use SciPy for the optional Krylov test.

```sh
python pilot/policy.py new-solvers --rounds 12 --krylov
```

1. **Fixed inputs.** Freeze each center's converged grid, transition and utility. The policy step uses the current logit keep probabilities p. Solve (I − β diag(p) P) Δ = TV − V and set V ← V + Δ. The raw Bellman residual must be below 2 × 10⁻¹⁴. All seven cases went from 31 residual checks to 5. The median for all seven fell from 2.95 to 2.84 ms.
2. **Coupled panel.** Refit the transition and run the entire inversion at each evaluation. The policy variant changes only the value increment, retaining relaxation 0.65. The Newton–Krylov variant starts with five regular sweeps. It uses one GMRES cycle of at most 12 directions with finite-difference Jacobian products, retaining the regular update if the trial fails to cut the maximum residual by 10%. Every method stops on the original undamped residual below 10⁻¹².

| Coupled Python calculation | Outer iterations | Map evaluations per point | Median per seven | Range |
| --- | ---: | ---: | ---: | ---: |
| Joint update | 70–77 | 70–77 | 208.23 ms | 205.40–210.48 |
| Conditional policy update | 59–65 | 59–65 | 213.74 ms | 209.32–221.08 |
| Newton–Krylov | 13–14 | 54–62 | 180.22 ms | 174.79–189.34 |

Twelve rounds cover all six orders twice. The conditional test alternates the order. The clock excludes validation, gradients, optimizer and inference. These are NumPy 2.5.1 and SciPy 1.18.0 results on the M1 Pro with one BLAS thread. The Rust table measures a different batch.

Against the independent joint solution the largest absolute gaps across all methods were 3.02 × 10⁻¹⁵ in sales shares, 2.12 × 10⁻¹⁴ in holdings and 1.33 × 10⁻¹⁴ in the objective adjoint. Re-solving both sides with each algorithm at the local steps above gave a maximum gradient difference of 1.81 × 10⁻¹⁰. See [per-point checks](measured/policy/checks.csv) and [rounds](measured/policy/timing.csv). These results cover this small, low-discount test only.
