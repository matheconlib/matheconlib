/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

public import MathEconLib.Mechanism.BilateralTrade.BuyerOffer
public import MathEconLib.SingleParameter.Choice
public import MathEconLib.SingleParameter.EnvelopeIC

/-!
# Optimal buyer offers as single-parameter choice

At price `p` the buyer receives the object with probability `F(p)` and makes an expected
payment of `p * F(p)`, where `F` is the seller's cost CDF. Staying out gives zero of each.
Universal IC compares the chosen offer with every allowed offer, including prices outside
the strategy's image. It is equivalent to optimality at every value in the declared interval.

The pointwise choice equivalence needs neither a buyer law nor an interval. For the interval
application the strategy is supplied by the caller, with arbitrary tie-breaking.

## References

Saurav Bellam (2026), *Improved Welfare Bounds for Buyer-Offering with a Reserve in Bilateral
Trade*, §2 and Appendix G, Definition 4. [arXiv:2612.03036](https://arxiv.org/abs/2612.03036).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace MathEconLib.BilateralTrade.BuyerOffer

/-- The buyer's single-parameter problem on `[a, b]`, with actions for naming a price or
staying out. -/
def offerProblem (costLaw : ValueDistribution) (a b : ℝ) (σ : ℝ → Offer) :
    SingleParameterProblem Offer where
  lowestType := a
  highestType := b
  allocation
    | none => 0
    | some p => cdf (costLaw : Measure ℝ) p
  allocation_range := by
    rintro (_ | p)
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨cdf_nonneg _ p, cdf_le_one _ p⟩
  payment
    | none => 0
    | some p => p * cdf (costLaw : Measure ℝ) p
  strategy := σ

variable {costLaw : ValueDistribution} {a b : ℝ} {σ : ℝ → Offer} {menu : Set ℝ}

/-- Price-menu best responses are exactly the choices induced by expected profit. -/
theorem isBestResponse_iff_mem_ofValue (v : ℝ) (o : Offer) :
    IsBestResponse costLaw menu v o ↔
      o ∈ Choice.ChoiceFunction.ofValue (profit costLaw v) (Offer.allowed menu) :=
  (Choice.ChoiceFunction.mem_ofValue (profit costLaw v)).symm

/-- The single-parameter payoff agrees with expected profit, including staying out. -/
theorem offerProblem_payoff (v : ℝ) (o : Offer) :
    (offerProblem costLaw a b σ).payoff v o = profit costLaw v o := by
  cases o <;> simp [SingleParameterProblem.payoff, offerProblem, sub_mul]

/-- Selecting a best response at every declared value is universal IC on the offer menu. -/
theorem offerProblem_hasUniversalIC_iff :
    (offerProblem costLaw a b σ).HasUniversalIC (Offer.allowed menu) ↔
      ∀ v ∈ Icc a b, IsBestResponse costLaw menu v (σ v) := by
  rw [SingleParameterProblem.hasUniversalIC_iff_mem_ofValue]
  have hpay (v : ℝ) : (offerProblem costLaw a b σ).payoff v = profit costLaw v :=
    funext (offerProblem_payoff v)
  simp only [hpay, isBestResponse_iff_mem_ofValue]
  rfl

/-- Trade probability is nondecreasing across the declared value interval under any selection
of best responses. -/
theorem offerProblem_q_monotoneOn (h : ∀ v ∈ Icc a b, IsBestResponse costLaw menu v (σ v)) :
    MonotoneOn (offerProblem costLaw a b σ).q (Icc a b) := by
  let _ := offerProblem_hasUniversalIC_iff.mpr h
  exact (offerProblem costLaw a b σ).q_monotoneOn

end MathEconLib.BilateralTrade.BuyerOffer
