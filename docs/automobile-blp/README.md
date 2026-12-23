# Mixed-logit recovery and automobile demand

At fixed tastes, which normalized utilities reproduce a given set of positive shares? [The recovery theorem](../../MathEconLib/Choice/Stochastic/MixedLogit/Recovery.lean) gives existence and uniqueness on a finite menu under its probability and measurability assumptions. [A two-type market](../../MathEconLibExamples/Choice/Stochastic/MixedLogit.lean) recovers the utility for an inside share of 16/21. Identifying the taste distribution requires additional restrictions.

The [mathematical guide](Mathematics.md) follows the calculation from shares to a joint demand and supply gradient. It explains when the derivative of profiled coefficients drops out and which linear systems the adjoints must solve. [Higher-order FRAC](../MixedLogitFRAC.md) treats the separate demand approximation and its error bounds.

[One demand system, four pricing rules](QuantalPricing.md) keeps the same quantities and costs under independent pricing, joint ownership, mixed Nash and logit quantal response. It gives an analytical solution for a two-price market and distinguishes equilibrium uniqueness from supply identification.

## Lean checks

Run from the repository root. No data or external estimation software is needed.

```sh
lake build MathEconLibTest.Choice.MixedLogitPublicImport \
  MathEconLibExamples.Choice.Stochastic.MixedLogit \
  MathEconLibTest.Econometrics.MixedLogitAutomobile
```

[Five exact examples](../../MathEconLibTest/Econometrics/MixedLogitAutomobile.lean) check the identities and a condition that rules out all constant costs for given deviations. A pricing first-order condition alone does not establish global profit maximization.

## Numerical companion

Victor H. Aguiar’s [joint automobile estimator](https://github.com/matheconlib/matheconlib/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/README.md) and [two-type comparison](https://github.com/matheconlib/matheconlib/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/MixedLogitGMM.md) are preserved at `10a21b7f`. The companion includes the Rust implementation, floating-point Lean driver, Rattle instructions, data preparation, [timings and accuracy checks](https://github.com/matheconlib/matheconlib/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/README.md#timing-and-accuracy) and [pricing experiment](https://github.com/matheconlib/matheconlib/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/Supply.md). These are empirical checks. Lean verifies the underlying identities under their stated hypotheses.

To reproduce the numerical work, run these commands from a MathEconLib clone, then follow the instructions in the separate checkout.

```sh
git fetch https://github.com/matheconlib/matheconlib.git 10a21b7fa963d54a6a45c9c6b53b91e90f53768b
git worktree add --detach ../blp-companion 10a21b7fa963d54a6a45c9c6b53b91e90f53768b
cd ../blp-companion
cat docs/automobile-blp/README.md
```
