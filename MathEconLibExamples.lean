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
public import MathEconLibExamples.Competition.Cournot.Potential
public import MathEconLibExamples.Competition.JointCaps
public import MathEconLibExamples.Competition.Permits
public import MathEconLibExamples.Competition.Pigou
public import MathEconLibExamples.Competition.SupportingPrice
public import MathEconLibExamples.Competition.Weitzman
public import MathEconLibExamples.Decision.BundleRiskAversion
public import MathEconLibExamples.Decision.RiskAversion
public import MathEconLibExamples.GameTheory.ExplicitComparisons
public import MathEconLibExamples.GameTheory.RockPaperScissors
public import MathEconLibExamples.GameTheory.TicTacToe
public import MathEconLibExamples.GameTheory.MatchingPennies
public import MathEconLibExamples.GameTheory.MatchingPenniesBestResponses
public import MathEconLibExamples.Matching.CountingFoundations
public import MathEconLibExamples.Matching.DistributiveMarriage
public import MathEconLibExamples.Matching.Improvements
public import MathEconLibExamples.Matching.JointPreservation
public import MathEconLibExamples.Matching.UnbalancedMarriage
public import MathEconLibExamples.Mechanism.PostedPriceUtility
public import MathEconLibExamples.Mechanism.FeasibleEfficiency
public import MathEconLibExamples.Mechanism.PriorityOptOut
public import MathEconLibExamples.Mechanism.TwoGoodEfficiency
public import MathEconLibExamples.Preferences.Finite
public import MathEconLibExamples.Probability.ComplementarySignals
public import MathEconLibExamples.RevealedPreference
public import MathEconLibExamples.RevealedPreference.WGARP
public import MathEconLibExamples.SingleParameter.BeckerCrime

/-!
# Mathematical economics examples

Concrete economic models illustrate the library's definitions and results.

## Main statements

* Matching pennies has a unique mixed Nash equilibrium: Both players randomize uniformly.
* Matching pennies has no pure Nash equilibrium.
* A Becker-inspired crime-choice model gives a threshold rule and deterrence results
  for individuals and aggregate crime under a fixed type distribution.
* A two-couple marriage market has distinct stable outcomes whose lattice join,
  meet, and intrinsic ideal representations are checked explicitly.
* Concrete marriage markets exercise the stable-matching counting foundations:
  an infeasible threshold, an unmatched man, an originally unacceptable
  reservation cutoff whose stability does not transfer back, and the empty market.
* Linear Cournot competition has an exact potential. When demand does not slope upward and
  marginal cost is at least the demand intercept, shutdown maximizes it, so shutdown is a
  Nash equilibrium of the game with nonnegative quantities.
* Applying Milgrom and Shannon's Theorem 4 shows that the optimal uniform posted price
  cannot fall when the buyer's value interval and the seller's continuation value
  rise, even though the feasible price interval moves with them.

## Tags

mathematical economics, examples, game theory, nash equilibrium, price theory
-/
