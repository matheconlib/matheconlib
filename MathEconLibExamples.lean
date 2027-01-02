/-
Copyright (c) 2026 Daniel Lyng, Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng, Victor H. Aguiar
-/
module

public import MathEconLibExamples.AllPurchase.UniformTwoBidder

public import MathEconLibExamples.AllPurchase.Welfare
public import MathEconLibExamples.AssetPricing.Bond
public import MathEconLibExamples.AssetPricing.DynamicTrading
public import MathEconLibExamples.AssetPricing.PortfolioAllocation
public import MathEconLibExamples.AssetPricing.CovariancePricing
public import MathEconLibExamples.AssetPricing.InfrastructureBudget
public import MathEconLibExamples.AssetPricing.TwoFundFrontier
public import MathEconLibExamples.AssetPricing.ConstrainedFrontier
public import MathEconLibExamples.Auction.Affiliation.WeightedEvents
public import MathEconLibExamples.Choice.Optimality
public import MathEconLibExamples.Choice.ProductionLot
public import MathEconLibExamples.Choice.RetailerSubstitution
public import MathEconLibExamples.Choice.SerialExpansion
public import MathEconLibExamples.Choice.SubstituteEnvelope
public import MathEconLibExamples.Choice.BudgetProject
public import MathEconLibExamples.Choice.RevolvingCredit
public import MathEconLibExamples.ComparativeStatics.Topkis
public import MathEconLibExamples.ComparativeStatics.UniformPricing
public import MathEconLibExamples.Competition.Cap
public import MathEconLibExamples.Competition.JointCaps
public import MathEconLibExamples.Competition.Permits
public import MathEconLibExamples.Competition.Pigou
public import MathEconLibExamples.Competition.SupportingPrice
public import MathEconLibExamples.Competition.Weitzman
public import MathEconLibExamples.ContractTheory.HiddenAction
public import MathEconLibExamples.Decision.BundleRiskAversion
public import MathEconLibExamples.Decision.CertaintyEquivalent
public import MathEconLibExamples.Decision.Continuity
public import MathEconLibExamples.Decision.ExpectedUtility
public import MathEconLibExamples.Decision.Independence
public import MathEconLibExamples.Decision.Lottery
public import MathEconLibExamples.Decision.RiskAversion
public import MathEconLibExamples.DynamicProgramming.EquipmentReplacement
public import MathEconLibExamples.DynamicProgramming.Harvest
public import MathEconLibExamples.Econometrics.AdaptiveGMM
public import MathEconLibExamples.Econometrics.AlreadyTreated
public import MathEconLibExamples.Econometrics.BoundedExclusion
public import MathEconLibExamples.Econometrics.DiDAdjustment
public import MathEconLibExamples.Econometrics.DiDComparison
public import MathEconLibExamples.Econometrics.DiDConfidence
public import MathEconLibExamples.Econometrics.DiDEventInference
public import MathEconLibExamples.Econometrics.DiDEventStudy
public import MathEconLibExamples.Econometrics.DiDInference
public import MathEconLibExamples.Econometrics.DiDParallel
public import MathEconLibExamples.Econometrics.DiDSampling
public import MathEconLibExamples.Econometrics.DiDSensitivity
public import MathEconLibExamples.Econometrics.DiDStrata
public import MathEconLibExamples.Econometrics.DiDUnified
public import MathEconLibExamples.Econometrics.DiDWeighted
public import MathEconLibExamples.Econometrics.LATE
public import MathEconLibExamples.Econometrics.DualRepresentation
public import MathEconLibExamples.Econometrics.Encouragement
public import MathEconLibExamples.Econometrics.ForecastCombination
public import MathEconLibExamples.Econometrics.PricingErrors
public import MathEconLibExamples.Econometrics.FrischWaughLovell
public import MathEconLibExamples.Econometrics.LinearIdentification
public import MathEconLibExamples.Econometrics.StaggeredDiD
public import MathEconLibExamples.Econometrics.StaggeredDiD.Aggregation
public import MathEconLibExamples.Econometrics.StaggeredDiD.Calendar
public import MathEconLibExamples.Econometrics.StaggeredDiD.Draw
public import MathEconLibExamples.Econometrics.StaggeredDiD.EventBridge
public import MathEconLibExamples.Econometrics.StaggeredDiD.Panel
public import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityBand
public import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityClusters
public import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityDispatch
public import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityIdentification
public import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityInference
public import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityPanel
public import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityProjection
public import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivitySharp
public import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityWeights
public import MathEconLibExamples.Econometrics.StaggeredDiD.Study
public import MathEconLibExamples.Econometrics.StaggeredDiD.StudyInference
public import MathEconLibExamples.Econometrics.SyntheticDiD
public import MathEconLibExamples.Econometrics.SyntheticDiD.Adoption
public import MathEconLibExamples.Econometrics.SyntheticDiD.ApproximateEstimates
public import MathEconLibExamples.Econometrics.SyntheticDiD.Attainment
public import MathEconLibExamples.Econometrics.SyntheticDiD.Basic
public import MathEconLibExamples.Econometrics.SyntheticDiD.BlockModel
public import MathEconLibExamples.Econometrics.SyntheticDiD.Bounds
public import MathEconLibExamples.Econometrics.SyntheticDiD.Cancellation
public import MathEconLibExamples.Econometrics.SyntheticDiD.Contrasts
public import MathEconLibExamples.Econometrics.SyntheticDiD.DonorPools
public import MathEconLibExamples.Econometrics.SyntheticDiD.Donors
public import MathEconLibExamples.Econometrics.SyntheticDiD.Estimator
public import MathEconLibExamples.Econometrics.SyntheticDiD.Factors
public import MathEconLibExamples.Econometrics.SyntheticDiD.Fit
public import MathEconLibExamples.Econometrics.SyntheticDiD.Identification
public import MathEconLibExamples.Econometrics.SyntheticDiD.Intervals
public import MathEconLibExamples.Econometrics.SyntheticDiD.JointTies
public import MathEconLibExamples.Econometrics.SyntheticDiD.LinearPrograms
public import MathEconLibExamples.Econometrics.SyntheticDiD.Optimality
public import MathEconLibExamples.Econometrics.SyntheticDiD.Paper
public import MathEconLibExamples.Econometrics.SyntheticDiD.Profile
public import MathEconLibExamples.Econometrics.SyntheticDiD.QuantileBounds
public import MathEconLibExamples.Econometrics.SyntheticDiD.QuantileCertificate
public import MathEconLibExamples.Econometrics.SyntheticDiD.QuantileCompression
public import MathEconLibExamples.Econometrics.SyntheticDiD.QuantileConvergence
public import MathEconLibExamples.Econometrics.SyntheticDiD.QuantileEstimator
public import MathEconLibExamples.Econometrics.SyntheticDiD.QuantileFit
public import MathEconLibExamples.Econometrics.SyntheticDiD.QuantileGram
public import MathEconLibExamples.Econometrics.SyntheticDiD.QuantileOptimality
public import MathEconLibExamples.Econometrics.SyntheticDiD.QuantileMean
public import MathEconLibExamples.Econometrics.SyntheticDiD.QuantilePanel
public import MathEconLibExamples.Econometrics.SyntheticDiD.QuantilePredictionBounds
public import MathEconLibExamples.Econometrics.SyntheticDiD.QuantileTransport
public import MathEconLibExamples.Econometrics.SyntheticDiD.Range
public import MathEconLibExamples.Econometrics.SyntheticDiD.Regression
public import MathEconLibExamples.Econometrics.SyntheticDiD.Sampling
public import MathEconLibExamples.Econometrics.SyntheticDiD.SimplexDescent
public import MathEconLibExamples.Econometrics.SyntheticDiD.SmallSystem
public import MathEconLibExamples.Econometrics.SyntheticDiD.Threshold
public import MathEconLibExamples.Econometrics.SyntheticDiD.Ties
public import MathEconLibExamples.GameTheory.BayesCorrelated
public import MathEconLibExamples.GameTheory.ExplicitComparisons
public import MathEconLibExamples.GameTheory.IntervalMinimax
public import MathEconLibExamples.GameTheory.RockPaperScissors
public import MathEconLibExamples.GameTheory.RockPaperScissorsMinimax
public import MathEconLibExamples.GameTheory.SparseClaims
public import MathEconLibExamples.GameTheory.TicTacToe
public import MathEconLibExamples.GameTheory.MatchingPennies
public import MathEconLibExamples.GameTheory.MatchingPenniesBestResponses
public import MathEconLibExamples.GameTheory.MatchingPenniesMinimax
public import MathEconLibExamples.Macroeconomics.Solow
public import MathEconLibExamples.Matching.CountingFoundations
public import MathEconLibExamples.Matching.DistributiveMarriage
public import MathEconLibExamples.Matching.Improvements
public import MathEconLibExamples.Matching.JointPreservation
public import MathEconLibExamples.Matching.UnbalancedMarriage
public import MathEconLibExamples.Mechanism.PostedPriceUtility
public import MathEconLibExamples.Mechanism.FeasibleEfficiency
public import MathEconLibExamples.Mechanism.PriorityOptOut
public import MathEconLibExamples.Mechanism.SecondPricePivot
public import MathEconLibExamples.Mechanism.TwoGoodEfficiency
public import MathEconLibExamples.Mechanism.TwoGoodPivot
public import MathEconLibExamples.Optimization.Liquidation
public import MathEconLibExamples.Preferences.Finite
public import MathEconLibExamples.Pricing.SingleParameter.BeckerCrime
public import MathEconLibExamples.Pricing.ValueDistribution.StochasticDominance
public import MathEconLibExamples.Pricing.ValueDistribution.UniformPricingGrid
public import MathEconLibExamples.PriceIndex.TwoRegionCES
public import MathEconLibExamples.Probability.ComplementarySignals
public import MathEconLibExamples.Probability.Lorenz
public import MathEconLibExamples.Probability.StochasticDominance
public import MathEconLibExamples.RevealedPreference
public import MathEconLibExamples.RevealedPreference.RenyInfinite
public import MathEconLibExamples.RevealedPreference.WGARP
public import MathEconLibExamples.Welfare.Pareto

/-!
# Mathematical economics examples

Concrete economic models illustrate the library's definitions and results.

## Main statements

* Staggered difference-in-differences identifies cohort effects and their weighted
  averages under explicit timing, anticipation and parallel-trends assumptions.
  Using an already-treated control subtracts the change in its own treatment effect.
  When trends are parallel within covariate strata, a correct control regression
  or covariate density ratio identifies each effect. Finite-sample intervals cover
  prespecified contrasts under independent panel sampling or fixed weighted
  averages under independent sampling of blocks. With imperfect adjustments,
  the interval widens by a weighted sum of products of known error bounds.
* Matching pennies has a unique mixed Nash equilibrium: Both players randomize uniformly.
* Matching pennies has no pure Nash equilibrium.
* Matching pennies and rock paper scissors have minimax value zero; matching pennies' pure security
  levels are `-1` and `1`.
* A Becker-inspired crime-choice model gives a threshold rule and deterrence results
  for individuals and aggregate crime under a fixed type distribution.
* A two-couple marriage market has distinct stable outcomes whose lattice join,
  meet, and intrinsic ideal representations are checked explicitly.
* Concrete marriage markets exercise the stable-matching counting foundations:
  an infeasible threshold, an unmatched man, an originally unacceptable
  reservation cutoff whose stability does not transfer back, and the empty market.
* Applying Milgrom and Shannon's Theorem 4 shows that the optimal uniform posted price
  cannot fall when the buyer's value interval and the seller's continuation value
  rise, even though the feasible price interval moves with them.
* Moving from a point mass at `0` to a fair coin on `{0, 1}` is a first-order stochastic
  improvement, so demand is weakly higher at every posted price; at price `1` it rises from `0`
  to `1 / 2` through buyers whose value equals the price.
* A seller limited to the prices `{0, 1/3, 2/3, 1}` with uniform values on `[0, 1]` loses exactly
  `1/36` relative to the optimal price `1/2`; the general grid certificate bounds the loss by
  `1/6`.
* On the outcomes `0 < 1 < 2`, the equal mixture of `1` and `2` dominates the equal mixture of
  `0` and `1`, so the signed utility `u i = i - 1` rises in expectation from `-1/2` to `1/2`. A
  lottery with a higher mean than the sure outcome `1` need not dominate it.
* In a two-action, two-outcome hidden-action contract model (`p_H = 3/4`, `p_L = 1/4`, `c_H = 1/2`,
  `c_L = 0`, `outside = 3/4`, `B = 2`), wages `(0, 3/2)`, `(3/2, 3/2)`, and `(1/2, 3/2)` separate
  high-effort IC, participation, and a reservation-level tie; a target-null boundary (`p_H = 1`,
  `p_L = 1/2`) exercises pointwise bounds off the target support, and a two-labeled-task client
  (`Fin 2 → Bool`, `FinDist.productD`) checks bundled and task-asymmetric wages.

* A discrete-time Solow economy has a general steady-state investment identity; the square-root
  specialization has a unique Golden Rule saving share on the selected steady-state branch,
  including the zero-saving boundary.
* In a two-region economy with constant elasticity of substitution two and shipping costs of two
  across regions, at most one third of a change in the log relative producer price passes through
  to the log relative basket price, and strictly less whenever the relative producer price changes.

## Tags

mathematical economics, examples, game theory, nash equilibrium, price theory
-/
