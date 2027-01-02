/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Auction.AllPurchase
public import MathEconLibExamples.AllPurchase.Basic
public import MathEconLibTest.Auction.CorrelatedValues
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Correlated all-purchase incentives

Two bidders share a fair Bernoulli value. For a bidder whose value is one, the marginal menu
assigns utility `1/2` to a purchase of `1/2`. The conditional all-purchase model assigns it
utility `-1/4`, and a purchase of zero gives zero in both menus. The ranking reversal holds
for every disintegrating belief version at this positive-probability type, with integrable
conditional payoffs.
-/

@[expose] public noncomputable section

open MathEconLib MathEconLib.Probability MeasureTheory ProbabilityTheory Set
open MathEconLib.GameTheory MathEconLib.GameTheory.BayesianPrior
open MathEconLib.Mechanism.Auctions
open MathEconLibTest.CorrelatedValues
open MathEconLib.Examples.AllPurchase

namespace MathEconLibTest.AllPurchaseConditional

local instance : MeasureSpace Bool where
  toMeasurableSpace := ⊤
  volume := @FinDist.toMeasure Bool _ ⊤ FinDist.uniform

local instance : MeasurableSingletonClass Bool := ⟨fun _ ↦ trivial⟩

local instance : IsProbabilityMeasure (volume : Measure Bool) := inferInstanceAs
  (IsProbabilityMeasure (FinDist.uniform : FinDist Bool).toMeasure)

/-- The shared all-purchase example with both valuations equal to the same Bernoulli draw. -/
def model : LinearScarcityAuction Bool 2 :=
  MathEconLib.Examples.AllPurchase.auction (fun _ ↦ value)
    (fun _ ↦ measurable_of_countable _)

local instance : model.toNetCostAuction.HasIdenticalTypes where
  θ_identical _ _ := IdentDistrib.refl (measurable_of_countable value).aemeasurable
  θmin_eq _ := rfl
  θmax_eq _ := rfl

/-- The model with its actual monetary mechanism and resale valuations. -/
def market : AllPurchaseBidderModel Bool 2 := model.toAllPurchaseBidderModel

/-- The fixed marginal menu for bidder zero against truthful opponents. -/
def marginalBidder : BidderProblem :=
  (model.toQuadraticCostProblem id measurable_id (fun _ ↦ Integrable.of_finite) 0).toBidderProblem

/-- At each realized type the opponent has the same value. -/
def beliefs : ConditionalBeliefs market.toNetCostAuction.typeLaw :=
  diagonalBeliefs market.toNetCostAuction (fun _ _ ↦ rfl)

/-- A measurable strategy profile in which each bidder purchases their value. -/
def truthful : market.inducedBayesianGame.Strategy := fun _ ↦ ⟨id, measurable_id⟩

private theorem wins_zero_iff (b : Fin 2 → ℝ) :
    (∀ j ≠ (0 : Fin 2), b j < b 0) ↔ b 1 < b 0 := by
  refine ⟨fun h ↦ h 1 (by decide), fun h j hj ↦ ?_⟩
  fin_cases j <;> simp_all

/-- The marginal calculation favors buying half an edition over buying zero. -/
theorem marginal_payoffs :
    marginalBidder.payoff 1 0 = 0 ∧ marginalBidder.payoff 1 (1 / 2) = 1 / 2 := by
  have h (b : ℝ) :
      marginalBidder.payoff 1 b = 1 * market.toNetCostAuction.q 0 b -
        market.toNetCostAuction.p 0 b := rfl
  rw [h, h]
  simp only [Auction.q, Auction.p, Auction.q_strat, Auction.p_strat, id_eq, integral_bool]
  norm_num [market, model, MathEconLib.Examples.AllPurchase.auction, bidderRules,
    Mechanism.payment, value, Set.indicator, wins_zero_iff, Fin.sum_univ_two]

/-- Observing value one, a bidder gets zero from buying nothing and loses a quarter from
buying half an edition. -/
theorem conditional_payoffs :
    market.conditionalUtility beliefs 0 1 0 truthful = 0 ∧
      market.conditionalUtility beliefs 0 1 (1 / 2) truthful = -(1 / 4) := by
  have h (b : ℝ) : market.conditionalUtility beliefs 0 1 b truthful =
      market.toNetCostAuction.conditionalUtility beliefs 0 1 b :=
    market.conditionalUtility_truthful_eq beliefs 0 1 b
  rw [h, h]
  simp only [Auction.conditionalUtility,
    Mechanism.DirectMechanism.Quasilinear.interimUtility_eq_integral]
  norm_num [beliefs, diagonalBeliefs, Kernel.deterministic_apply, market, model,
    MathEconLib.Examples.AllPurchase.auction, bidderRules, Auction.valuationEnvironment,
    Mechanism.QuasilinearEnvironment.ofPrivate, BayesianPrior.insert, Equiv.piSplitAt,
    Set.indicator, wins_zero_iff, Fin.sum_univ_two]

private theorem beliefs_at_one (B : ConditionalBeliefs market.toNetCostAuction.typeLaw) :
    B.opponents 0 1 = beliefs.opponents 0 1 :=
  beliefs_at_realized_type market.toNetCostAuction (fun _ _ ↦ rfl) B 0 true

/-- The conditional payoff of every purchase is integrable at the type used in the comparison. -/
theorem conditional_integrable (B : ConditionalBeliefs market.toNetCostAuction.typeLaw) (b : ℝ) :
    Integrable (market.inducedBayesianGame.interimPayoffActionIntegrand 0 1 b truthful)
      (B.opponents 0 1) := by
  rw [beliefs_at_one B]
  simp only [beliefs, diagonalBeliefs, Kernel.deterministic_apply]
  exact integrable_dirac (by simp)

/-- Every compatible belief version reverses the ranking of purchases at value one. -/
theorem ranking_reversal (B : ConditionalBeliefs market.toNetCostAuction.typeLaw) :
    marginalBidder.payoff 1 0 < marginalBidder.payoff 1 (1 / 2) ∧
      market.conditionalUtility B 0 1 (1 / 2) truthful <
        market.conditionalUtility B 0 1 0 truthful := by
  have h (b : ℝ) :
      market.conditionalUtility B 0 1 b truthful =
        market.conditionalUtility beliefs 0 1 b truthful := by
    simp only [AllPurchaseBidderModel.conditionalUtility, BayesianGame.interimPayoffAction,
      beliefs_at_one B]
  rw [marginal_payoffs.1, marginal_payoffs.2, h, h, conditional_payoffs.1, conditional_payoffs.2]
  norm_num

/-- A strategy profile in which each bidder always purchases zero. -/
def zeroPurchases : market.inducedBayesianGame.Strategy := fun _ ↦ ⟨fun _ ↦ 0, measurable_const⟩

/-- If the opponent always purchases zero, the same half-edition purchase wins the prize. -/
theorem conditional_against_zero_purchases :
    market.conditionalUtility beliefs 0 1 (1 / 2) zeroPurchases = 5 / 4 := by
  rw [market.conditionalUtility_eq_integral beliefs 0 1 (1 / 2) zeroPurchases]
  have hPrice : market.spec.price = 2 := rfl
  have hScarcity (total : ℝ) : market.spec.φ total = 3 - total := rfl
  norm_num [zeroPurchases, beliefs, diagonalBeliefs, Kernel.deterministic_apply, market, model,
    MathEconLib.Examples.AllPurchase.auction, bidderRules, bidderSpec,
    AllPurchaseBidderSpec.toSpec, AllPurchaseSpec.netCost, hPrice, hScarcity,
    Set.indicator, wins_zero_iff, Fin.sum_univ_two]

end MathEconLibTest.AllPurchaseConditional
