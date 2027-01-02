/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.Adoption
public import MathEconLibExamples.Econometrics.SyntheticDiD.ApproximateEstimates
public import MathEconLibExamples.Econometrics.SyntheticDiD.Bounds
public import MathEconLibExamples.Econometrics.SyntheticDiD.Cancellation
public import MathEconLibExamples.Econometrics.SyntheticDiD.Factors
public import MathEconLibExamples.Econometrics.SyntheticDiD.Optimality
public import MathEconLibExamples.Econometrics.SyntheticDiD.Paper
public import MathEconLibExamples.Econometrics.SyntheticDiD.Profile
public import MathEconLibExamples.Econometrics.SyntheticDiD.QuantileCompression
public import MathEconLibExamples.Econometrics.SyntheticDiD.QuantileConvergence
public import MathEconLibExamples.Econometrics.SyntheticDiD.QuantileEstimator
public import MathEconLibExamples.Econometrics.SyntheticDiD.QuantileGram
public import MathEconLibExamples.Econometrics.SyntheticDiD.QuantilePredictionBounds
public import MathEconLibExamples.Econometrics.SyntheticDiD.Sampling
public import MathEconLibExamples.Econometrics.SyntheticDiD.SmallSystem

/-!
# Synthetic difference in differences

Use this umbrella for the entire example or import one component directly.

* `Contrasts` compares given convex weights. `Donors` fits donors at fixed dates.
* `Estimator` adds time fitting. `Paper` implements the common-adoption objective
  and connects its solutions to the weighted fixed-effects regression.
* `Profile`, `Threshold` and `SmallSystem` certify the analytical donor fit.
* `Cancellation` states when the time regression gives the same effect by itself.
* `Adoption` extracts a block using the shared potential-response calendar.
* `Bounds` connects attainable effects and optimization over tied weights.
* `QuantileEstimator` fits distributional controls and checks whether donor
  pools support one missing quantile curve, optionally at a specified mean.
* `QuantileConvergence` bounds the loss and time to a certified fit.
  `QuantileGram` and `QuantileCompression` support large rank grids.
  `QuantilePredictionBounds` bounds full-grid predictions using bin averages.
  See `docs/SyntheticDiDQuantileOptimization.md` for prediction stability.
* `ApproximateEstimates` bounds all exact estimates from two feasible weight reports.
* `Sampling` transfers a supplied joint error bound to adaptive weights.

See `docs/SyntheticDiD.md` for assumptions, examples and the roadmap.
-/
