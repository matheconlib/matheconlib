# Repurchase demand with fitted expectations and Bayesian learning

Can the same share inversion recover flow utilities when consumers keep a durable good until they replace it? This four-year example solves for the distribution of holdings, inclusive values and mean utilities. The numerical check is self-contained with Python and NumPy.

See the [seven-point fitted AR(1) benchmark](pilot/README.md) for the numerical adjoint, comparisons of clipped and interior slopes, and the Rust worker profiles.

## Run

From this directory run `python check.py`. The [standalone calculation](check.py) reads only market primitives and simulated shares when solving each model. It uses the other entries of [the fixture](reference.json) for checks after convergence. Both versions use three products per year, four equally weighted, persistent types, discount factor 0.4, no entry or exit, and a unit mass of households initially holding nothing.

The example generates a separate panel of shares for each expectations model at the same underlying utilities. This isolates recovery of known values. Comparing the fits does not establish which expectations model explains empirical data.

## Recovering sales and holdings

For type $i$, product $j$ and year $t$, let $\delta_{jt}$ denote mean utility, $\mu_{ijt}$ the type deviation and $b_p p_{jt}$ the price term paid once at purchase, with $b_p<0$. A buyer retains the flow $f_{ijt}=\delta_{jt}+\mu_{ijt}-b_p p_{jt}$. The no-product flow is zero. Let $x_{it}$ be the inclusive value of available purchases, $h$ a previous holding and $E_{it}$ the expectation operator for next period. The keep and buy indices are

$$K_{ith}=f_{ih}+\beta E_{it}V_{ih},\qquad B_{ijt}=\delta_{jt}+\mu_{ijt}+\beta E_{it}V_{i,jt}.$$

With independent logit shocks, the holding value at the current state is $\log(\exp x_{it}+\exp K_{ith})$, and a consistent inclusive value satisfies $x_{it}=\log\sum_j\exp B_{ijt}$.

Given candidate values and inclusive values, the mass $M_{ith}$ entering a period is determined by previous choices. The share equation gives an explicit update for that period's mean utilities.

$$\delta_{jt}=\log s_{jt}-\log\sum_i \exp(\mu_{ijt}+\beta E_{it}V_{i,jt})\sum_h \frac{M_{ith}}{\exp x_{it}+\exp K_{ith}}.$$

The script then recomputes inclusive values, updates holdings using normalized keep and buy probabilities, and takes one Bellman step. The standalone iteration uses relaxation 0.65 and stops when the maximum undamped state change falls below $10^{-12}$. It starts from log odds of aggregate purchase shares and zero holding values. The test verifies that each type's mass is conserved.

## Two expectations models

- **Fitted AR(1).** Each type estimates a first-order regression on its current inclusive-value path. The slope is clipped to the interval from −0.95 to 0.95. The intercept and innovation scale are recomputed. The ten-point value grid adapts to the observations and the forecast distribution. Interpolation holds the lower endpoint constant and extends the top segment linearly.
- **Bayesian learning.** The regime is fixed and unobserved. The prior probability of regime 1 is 0.4. For current probability $q$ and simulated observation $y$, let $L_k(y\mid x)$ be the regime-specific Gaussian density. The next probability is $qL_1/[(1-q)L_0+qL_1]$. Each Bellman update integrates over both regimes and the posterior induced by each simulated transition. It uses bilinear interpolation on ten value points in $[-6,4]$ and five belief points in $[0,1]$, with bounded endpoints. Both models use five Gaussian quadrature nodes per regime.

## Independent comparison

The unified solver uses an Anderson-accelerated joint mapping followed by nested refinement for fitted AR(1) expectations. The learning model uses nested inversion and sparse Newton steps for the holding values. The independent NumPy solver takes a damped simultaneous update in both models. It matches the following records on the supplied panel.

| Maximum absolute difference | Fitted AR(1) | Learning |
|---|---:|---:|
| Mean utilities | 2.04 × 10⁻¹⁴ | 1.24 × 10⁻¹³ |
| Product shares | 1.69 × 10⁻¹⁵ | 1.65 × 10⁻¹⁴ |
| Inclusive values | 5.16 × 10⁻¹³ | 2.92 × 10⁻¹³ |
| Holding masses | 1.40 × 10⁻¹⁴ | 9.99 × 10⁻¹⁶ |
| Purchase probabilities | 3.83 × 10⁻¹⁴ | 4.41 × 10⁻¹⁴ |
| Regime posterior | N/A | 1.68 × 10⁻¹³ |

The [full model application](repurchase.py) additionally compares joint and nested inversion under fitted expectations and evaluates the learning model at fixed structural parameters using GMM and a full demand likelihood. Consumer learning and Bayesian estimation of structural parameters are separate choices. The synthetic fixture exercises calculations and does not support empirical inference.

To reproduce the estimation targets as well, use the [unified PyBLP 1.3.0+unified.3 source](https://github.com/mmecon/pyblp_unified/tree/94630620c25d7b38c810e2bf28951ec59a6b19a9) in an isolated Python environment. Run `python repurchase.py` and `python reference.py`. The [reference script](reference.py) verifies the stored values or writes a fresh fixture with `--write new.json`. The optional scripts require the unified version. The standalone check above only needs NumPy.

To install the exact revision in a fresh virtual environment, run

```sh
python -m pip install "git+https://github.com/mmecon/pyblp_unified.git@94630620c25d7b38c810e2bf28951ec59a6b19a9"
```

## Sources

- Gautam Gowrisankaran and Marc Rysman (2012), [Dynamics of Consumer Demand for New Durable Goods](https://doi.org/10.1086/669540), *Journal of Political Economy* 120(6), 1173–1219. The example uses inclusive-value sufficiency and replacement demand on a small synthetic panel.
- Takeshi Fukasawa (2025), [Fast and simple inner-loop algorithms of static / dynamic BLP estimations](https://arxiv.org/abs/2404.04494), Section 6.2.2. The simultaneous map adapts the inversion idea to explicit holdings. The two-regime learning model is an additional specification.

These calculations check a finite numerical example. They provide no general convergence theorem, error bound for the continuous model, or formal Lean proof.
