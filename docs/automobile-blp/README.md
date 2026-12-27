# Mixed-logit recovery and automobile demand

At fixed tastes, which normalized utilities reproduce a given set of positive shares? [The recovery theorem](../../MathEconLib/Choice/Stochastic/MixedLogit.lean#L79) gives existence and uniqueness on a finite menu under its probability and measurability assumptions. [A two-type market](../../MathEconLibExamples/Choice/Stochastic/MixedLogit.lean#L114) recovers `log 2` for an inside share of 16/21. Identifying the taste distribution requires additional restrictions.

The [mathematical guide](Mathematics.md) follows the calculation from shares to a joint demand and supply gradient. It explains when the derivative of profiled coefficients drops out and which linear systems the adjoints must solve. [Higher-order FRAC](../MixedLogitFRAC.md) treats the separate demand approximation and its error bounds.

[One demand system, four pricing rules](QuantalPricing.md) keeps the same quantities and costs under independent pricing, joint ownership, mixed Nash and logit quantal response. It gives an analytical solution for a two-price market and distinguishes equilibrium uniqueness from supply identification.

## Lean checks

Run from the repository root. No data or external estimation software is needed.

```sh
lake build MathEconLibTest.Choice.MixedLogitPublicImport \
  MathEconLibExamples.Choice.Stochastic.MixedLogit \
  MathEconLibTest.Econometrics.MixedLogitAutomobile \
  MathEconLibTest.Econometrics.MixedLogitPolynomialGMM
```

[Five exact examples](../../MathEconLibTest/Econometrics/MixedLogitAutomobile.lean) check the identities and a sufficient condition to rule out all constant marginal costs for the selected feasible deviations. A pricing first-order condition alone does not establish global profit maximization.

[Two minimization checks](../../MathEconLibTest/Econometrics/MixedLogitPolynomialGMM.lean) show why a candidate must be feasible. For $q(v)=v$ on $[0,1]$, $0$ minimizes the objective. The value $-1$ beats every candidate but lies outside the interval.

## Numerical companion

Victor H. Aguiar’s [joint automobile estimator](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/README.md) and [two-type comparison](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/MixedLogitGMM.md) are preserved at `10a21b7f`. The companion includes the Rust implementation, floating-point Lean driver, Rattle instructions, data preparation, [timings and accuracy checks](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/README.md#timing-and-accuracy) and [pricing experiment](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/Supply.md). These are empirical checks. Lean verifies the underlying identities under their stated hypotheses.

The [Rust BLP project](https://github.com/vaguiarl/rust-blp) hosts the live implementation. For the exact automobile benchmark, fetch its archive tag independently and check the commit before running the pinned instructions. The tag preserves the original repository layout.

```sh
git clone --single-branch --branch archive/automobile-10a21b7f https://github.com/vaguiarl/rust-blp.git ../automobile-companion
cd ../automobile-companion
test "$(git rev-parse HEAD)" = 10a21b7fa963d54a6a45c9c6b53b91e90f53768b
cat docs/automobile-blp/README.md
```
