/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

public import MathEconLib.Mechanism.BilateralTrade.TwoCost

/-!
# Choosing a reserve before the buyer breaks ties

With two possible costs, the designer can choose one reserve before observing the buyer's
tie-breaking rule. If any selection fails at the low reserve, pair it with each selection at
the high reserve in `two_thirds_mul_firstBestGains_le_max`.

## References

This is a corollary of the two-cost bound in Saurav Bellam (2026), *Improved Welfare Bounds
for Buyer-Offering with a Reserve in Bilateral Trade*, §3.1, Theorem 1.
[arXiv:2612.03036](https://arxiv.org/abs/2612.03036).
-/

public section

open MeasureTheory Set

namespace MathEconLib.BilateralTrade.BuyerOffer

variable {costLaw : ValueDistribution} (valueLaw : ValueDistribution) {c₁ c₂ : ℝ}
  {σL σH : ℝ → Offer}

/-- One of the two reserves guarantees at least two thirds of expected first-best gains for
every almost-everywhere optimal selection with integrable gains. The witnesses `σL` and `σH`
ensure that the guarantee is nonvacuous at either reserve. -/
theorem exists_reserve_forall_bestResponses (hc : c₁ < c₂)
    (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂)
    (hL : ∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici c₁) v (σL v))
    (hH : ∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici c₂) v (σH v))
    (h₀ : Integrable (firstBestGains costLaw) (valueLaw : Measure ℝ))
    (h₁ : Integrable (fun v ↦ gains costLaw v (σL v)) (valueLaw : Measure ℝ))
    (h₂ : Integrable (fun v ↦ gains costLaw v (σH v)) (valueLaw : Measure ℝ)) :
    ∃ r ∈ ({c₁, c₂} : Set ℝ),
      (∃ σ : ℝ → Offer, (∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici r) v (σ v)) ∧
        Integrable (fun v ↦ gains costLaw v (σ v)) (valueLaw : Measure ℝ)) ∧
      ∀ σ : ℝ → Offer,
      (∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici r) v (σ v)) →
      Integrable (fun v ↦ gains costLaw v (σ v)) (valueLaw : Measure ℝ) →
      2 / 3 * ∫ v, firstBestGains costLaw v ∂(valueLaw : Measure ℝ) ≤
        ∫ v, gains costLaw v (σ v) ∂(valueLaw : Measure ℝ) := by
  by_cases h : ∀ σ : ℝ → Offer,
      (∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici c₁) v (σ v)) →
      Integrable (fun v ↦ gains costLaw v (σ v)) (valueLaw : Measure ℝ) →
      2 / 3 * ∫ v, firstBestGains costLaw v ∂(valueLaw : Measure ℝ) ≤
        ∫ v, gains costLaw v (σ v) ∂(valueLaw : Measure ℝ)
  · exact ⟨c₁, by simp, ⟨σL, hL, h₁⟩, h⟩
  obtain ⟨σ, hσ⟩ := not_forall.mp h
  obtain ⟨hopt, hσ⟩ := not_imp.mp hσ
  obtain ⟨hint, hbad⟩ := not_imp.mp hσ
  refine ⟨c₂, by simp, ⟨σH, hH, h₂⟩, fun τ hτ hiτ ↦ ?_⟩
  have hmax := two_thirds_mul_firstBestGains_le_max valueLaw hc hcost hopt hτ h₀ hint hiτ
  exact (le_max_iff.mp hmax).resolve_left hbad

end MathEconLib.BilateralTrade.BuyerOffer
