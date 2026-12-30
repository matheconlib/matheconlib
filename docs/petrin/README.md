# Petrin survey moments, pricing and inference

With fixed draws and vehicle classes, matching product shares fixes the mass of buyers in each class. Who buys can still change. Eight survey ratios therefore have fixed denominators along an exact inversion path. The remaining two condition on income groups including nonbuyers. The [mathematical guide](METHODS.md) explains how their contributions enter a joint demand and pricing gradient and how inference uses the forward derivatives.

**Can a survey ratio that never moves affect a gradient?** Yes, if the criterion ties its residual to a market residual. In the [one-product example](METHODS.md#a-constant-survey-ratio-can-change-the-score), the derivative is $1/4$ with that cross weight and zero without it. The [sign and weight conversion](METHODS.md#how-the-survey-signs-and-weights-translate) explains why reversing the survey residual alone can reverse the derivative. The Rust benchmark uses a block-diagonal weight.

## Lean checks

Run from the repository root. Both targets use exact examples and require no survey files.

```sh
lake build MathEconLibTest.Econometrics.PetrinSurveyAdjoint \
  MathEconLibTest.Econometrics.PetrinFull
```

The [survey checks](../../MathEconLibTest/Econometrics/PetrinSurveyAdjoint.lean) and [joint checks](../../MathEconLibTest/Econometrics/PetrinFull.lean) exercise the algebra. [Ordered reduction](../../MathEconLibExamples/Econometrics/OrderedMarketReduction.lean) assumes correct indexed replies. The [scoped audit](METHODS.md#check-the-proof-boundary) and runtime tests cover different questions.

## Numerical companion

Mirlind Mustafa contributed [the survey example](https://github.com/matheconlib/matheconlib/pull/956), the [Unified.6 combined adjoint and persistent workers](https://github.com/mmecon/pyblp_unified/tree/bc502587a6c1b74143aa57128aedabafc6f31fe2), and the comparison traces. Victor H. Aguiar’s [Rust implementation and reproduction guide](https://github.com/vaguiarl/rust-blp/blob/f969e68699cc7499e46321b25820ace4f42d1e7c/docs/petrin/README.md) are pinned at `f969e686`. The [paired timings](https://github.com/vaguiarl/rust-blp/blob/f969e68699cc7499e46321b25820ace4f42d1e7c/docs/petrin/README.md#persistent-workers-in-rust), [38 estimates](https://github.com/vaguiarl/rust-blp/blob/f969e68699cc7499e46321b25820ace4f42d1e7c/docs/petrin/results/estimates.csv) and [gradient checks](https://github.com/vaguiarl/rust-blp/blob/f969e68699cc7499e46321b25820ace4f42d1e7c/docs/petrin/results/profile_check.csv) report numerical evidence. The Lean results are conditional on the specified equations and exact solves.

The [Rust BLP project](https://github.com/vaguiarl/rust-blp) hosts the live implementation. For the exact Petrin benchmark, fetch its archive tag independently and check the commit before running the pinned instructions. The tag preserves the original repository layout.

```sh
git clone --single-branch --branch archive/petrin-f969e686 https://github.com/vaguiarl/rust-blp.git ../petrin-companion
cd ../petrin-companion
test "$(git rev-parse HEAD)" = f969e68699cc7499e46321b25820ace4f42d1e7c
cat docs/petrin/README.md
```
