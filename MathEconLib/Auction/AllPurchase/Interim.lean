/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Auction.AllPurchase.BidderModel

/-!
# Conditional interim utility in all-purchase auctions

The monetary mechanism and its resale valuation induce a Bayesian game under the joint bidder
type law. Its interim payoff evaluates a proposed purchase using opponents' types conditional
on the bidder's true value and opponents' actions under the supplied measurable strategy profile.

Use the induced game's `HasIntegrableInterimDeviations` and `IsAEInterimBestResponse` for
almost-everywhere comparisons over all real purchases. At any specific type the selected belief
version determines the comparison, and both payoff integrands need to be integrable. For truthful
bidding, the existing conditional auction utilities, participation predicate, and quasilinear BIC
API apply through the utility and BIC bridges below.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open MathEconLib.GameTheory MathEconLib.GameTheory.BayesianPrior
open MathEconLib.Mechanism.Auctions

namespace MathEconLib.AllPurchaseBidderModel

variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
variable {n : ℕ} (A : AllPurchaseBidderModel Ω n)

/-- The monetary all-purchase mechanism with its resale valuations, viewed as a Bayesian game. -/
def inducedBayesianGame : BayesianGame (Fin n) (fun _ ↦ ℝ) (fun _ ↦ ℝ) ℝ :=
  A.toMechanism.inducedBayesianGame A.environment

/-- Charging gross expenditure and valuing resale gives the same game as subtracting net costs. -/
theorem inducedBayesianGame_eq_netCostAuction :
    A.inducedBayesianGame =
      A.toNetCostAuction.rules.inducedBayesianGame (Auction.valuationEnvironment n) := by
  unfold inducedBayesianGame Mechanism.inducedBayesianGame
  congr 1
  funext i bids θ
  exact A.spec.utility_toMechanism i θ bids

/-- Utility is jointly measurable in purchases and true values. -/
theorem measurable_inducedBayesianGame_payoff (i : Fin n) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      A.inducedBayesianGame.payoff i p.1 p.2) := by
  rw [A.inducedBayesianGame_eq_netCostAuction]
  simp only [Mechanism.inducedBayesianGame_payoff, Mechanism.QuasilinearEnvironment.utility,
    Auction.valuationEnvironment, Mechanism.QuasilinearEnvironment.value_ofPrivate,
    A.spec.transfer_eq]
  have htotal : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ ∑ j, p.1 j) :=
    Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_fst
  exact (((measurable_pi_apply i).comp measurable_snd).mul
    ((A.toNetCostAuction.outcome_measurable i).comp measurable_fst)).add
    (((measurable_const.sub (A.spec.φ_continuous.measurable.comp htotal)).mul
      ((measurable_pi_apply i).comp measurable_fst)).neg)

/-- Conditional utility of purchasing `b` at true value `v` against opponents using `s`.
The conditional belief is selected at `v`. The integral represents a finite expected utility
when its payoff integrand is integrable. -/
abbrev conditionalUtility (B : ConditionalBeliefs A.toNetCostAuction.typeLaw)
    (i : Fin n) (v b : ℝ) (s : A.inducedBayesianGame.Strategy) : ℝ :=
  A.inducedBayesianGame.interimPayoffAction A.toNetCostAuction.typeLaw B i v b s

/-- The conditional integrand is prize value net of the cost of the deviating purchase. -/
theorem conditionalUtility_eq_integral (B : ConditionalBeliefs A.toNetCostAuction.typeLaw)
    (i : Fin n) (v b : ℝ) (s : A.inducedBayesianGame.Strategy) :
    A.conditionalUtility B i v b s =
      ∫ θo, (let θ := insert i v θo
             let bids := Function.update (fun j ↦ (s j).1 (θ j)) i b
             v * A.toNetCostAuction.rules.outcome bids i -
               A.spec.toSpec.netCost A.spec.φ i bids) ∂(B.opponents i v) := by
  unfold conditionalUtility BayesianGame.interimPayoffAction
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro θo
  let θ := insert i v θo
  let bids := Function.update (fun j ↦ (s j).1 (θ j)) i b
  change A.environment.utility A.toMechanism i θ bids =
    v * A.toNetCostAuction.rules.outcome bids i - A.spec.toSpec.netCost A.spec.φ i bids
  have hθ : θ i = v := insert_self i v θo
  calc
    A.environment.utility A.toMechanism i θ bids =
        θ i * (A.spec.toMechanism.outcome bids).prize i -
          A.spec.toSpec.netCost A.spec.φ i bids :=
      A.spec.toSpec.utility_eq A.spec.φ i θ bids
    _ = _ := by simp only [hθ, AllPurchaseBidderSpec.toMechanism]

/-- Truthful opponents recover the existing conditional utility on the net-cost auction. -/
theorem conditionalUtility_truthful_eq (B : ConditionalBeliefs A.toNetCostAuction.typeLaw)
    (i : Fin n) (v b : ℝ) :
    A.conditionalUtility B i v b (fun _ ↦ ⟨id, measurable_id⟩) =
      A.toNetCostAuction.conditionalUtility B i v b := by
  unfold conditionalUtility Auction.conditionalUtility
  rw [A.inducedBayesianGame_eq_netCostAuction]
  rfl

/-- The monetary mechanism and net-cost auction give the same truthful BIC condition
on the declared intervals, including conditional integrability. -/
theorem isBICOn_iff_netCostAuction (B : ConditionalBeliefs A.toNetCostAuction.typeLaw) :
    Mechanism.DirectMechanism.Quasilinear.IsBICOn A.environment A.toMechanism
      A.toNetCostAuction.typeLaw B A.toNetCostAuction.interval ↔ A.toNetCostAuction.BIC B := by
  rw [Auction.BIC, Mechanism.DirectMechanism.Quasilinear.isBICOn_iff,
    Mechanism.DirectMechanism.Quasilinear.isBICOn_iff]
  simp_rw [show ∀ i θ bids, A.environment.utility A.toMechanism i θ bids =
      (Auction.valuationEnvironment n).utility A.toNetCostAuction.rules i θ bids
    from A.spec.utility_toMechanism]

end MathEconLib.AllPurchaseBidderModel
