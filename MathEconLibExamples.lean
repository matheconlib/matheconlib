/-
Copyright (c) 2026 Daniel Lyng, Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng, Victor H. Aguiar
-/
module

public import MathEconLibExamples.AllPurchase.UniformTwoBidder

public import MathEconLibExamples.AllPurchase.Welfare
public import MathEconLibExamples.Choice.Optimality
public import MathEconLibExamples.Choice.RetailerSubstitution
public import MathEconLibExamples.Choice.SubstituteEnvelope
public import MathEconLibExamples.Choice.BudgetProject
public import MathEconLibExamples.ComparativeStatics.UniformPricing
public import MathEconLibExamples.Competition.Cap
public import MathEconLibExamples.Competition.JointCaps
public import MathEconLibExamples.Competition.Permits
public import MathEconLibExamples.Competition.Pigou
public import MathEconLibExamples.Competition.SupportingPrice
public import MathEconLibExamples.Competition.Weitzman
public import MathEconLibExamples.Decision.BundleRiskAversion
public import MathEconLibExamples.Decision.CertaintyEquivalent
public import MathEconLibExamples.Decision.RiskAversion
public import MathEconLibExamples.DynamicProgramming.EquipmentReplacement
public import MathEconLibExamples.Econometrics.BoundedExclusion
public import MathEconLibExamples.GameTheory.ExplicitComparisons
public import MathEconLibExamples.GameTheory.RockPaperScissors
public import MathEconLibExamples.GameTheory.RockPaperScissorsMinimax
public import MathEconLibExamples.GameTheory.TicTacToe
public import MathEconLibExamples.GameTheory.MatchingPennies
public import MathEconLibExamples.GameTheory.MatchingPenniesBestResponses
public import MathEconLibExamples.GameTheory.MatchingPenniesMinimax
public import MathEconLibExamples.Macroeconomics.GalorWeil.Composition
public import MathEconLibExamples.Macroeconomics.GalorWeil.FamilySeparation
public import MathEconLibExamples.Macroeconomics.GalorWeil.FertilityPolicy
public import MathEconLibExamples.Macroeconomics.GalorWeil.InnovationCrossing
public import MathEconLibExamples.Macroeconomics.GalorWeil.ReturnResult
public import MathEconLibExamples.Macroeconomics.GalorWeil.ReturnStationary
public import MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedBookRepair
public import MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedBoundary
public import MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedInadaShape
public import MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedMoavLimit
public import MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedMoavWage
public import MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedRecurrence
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
public import MathEconLibExamples.Preferences.Finite
public import MathEconLibExamples.Probability.ComplementarySignals
public import MathEconLibExamples.Probability.Lorenz
public import MathEconLibExamples.Probability.StochasticDominance
public import MathEconLibExamples.RevealedPreference
public import MathEconLibExamples.RevealedPreference.WGARP
public import MathEconLibExamples.SingleParameter.BeckerCrime
public import MathEconLibExamples.ValueDistribution.StochasticDominance
public import MathEconLibExamples.ValueDistribution.UniformPricingGrid

/-!
# Mathematical economics examples

Concrete economic models illustrate the library's definitions and results.

## Main statements

* In the unified growth examples, parental time costs determine fertility given schooling.
  Relative fertility determines which household type gains population share.
* In a two-stock innovation model, positive human research and nondecreasing productivity
  imply that machine capability exceeds every fixed task requirement in finite time.
  See the [guide to the Galor examples](docs/GalorGrowth.md) for the assumptions and proofs.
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

## Tags

mathematical economics, examples, game theory, nash equilibrium, price theory
-/
