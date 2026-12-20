/-
Copyright (c) 2026 Saurav Bellam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Saurav Bellam
-/
module

public import MathEconLib

/-!
# Public-import pins for buyer's offers from a price menu

These checks import only `MathEconLib`. They pin `BuyerOffer.IsBestResponse` and the statements of
the two-thirds bound for two-cost sellers, at one value and in expectation. Boundary cases cover
the empty menu, a fixed price, the seller's acceptance at a tie, and integrability under a lower
bound on costs.
-/

open MeasureTheory ProbabilityTheory Set
open MathEconLib MathEconLib.BilateralTrade MathEconLib.BilateralTrade.BuyerOffer

variable {costLaw valueLaw : ValueDistribution} {menu : Set ℝ} {c₁ c₂ m v p : ℝ} {o oL oH : Offer}
  {σL σH : ℝ → Offer}

/-! ### Offers and best responses -/

example : (none : Offer) ∈ Offer.allowed menu := Offer.none_mem_allowed menu

example : (some p : Offer) ∈ Offer.allowed menu ↔ p ∈ menu := Offer.some_mem_allowed

example : profit costLaw v none = 0 := rfl

example : profit costLaw v (some p) = (v - p) * cdf (costLaw : Measure ℝ) p := rfl

example : gains costLaw v none = 0 := rfl

example : gains costLaw v (some p) = ∫ c in Iic p, (v - c) ∂(costLaw : Measure ℝ) := rfl

example : BuyerOffer.firstBestGains costLaw v = ∫ c, max (v - c) 0 ∂(costLaw : Measure ℝ) := rfl

/-- A best response is feasible and optimal among the allowed offers, in the sense of `IsMaxOn`. -/
example :
    IsBestResponse costLaw menu v o ↔
      o ∈ Offer.allowed menu ∧ IsMaxOn (profit costLaw v) (Offer.allowed menu) o :=
  Iff.rfl

example :
    IsBestResponse costLaw menu v o ↔
      o ∈ Offer.allowed menu ∧
        ∀ o' ∈ Offer.allowed menu, profit costLaw v o' ≤ profit costLaw v o :=
  isBestResponse_iff

/-- Staying out is available under every menu, so a best response makes no expected loss. -/
example (h : IsBestResponse costLaw menu v o) : 0 ≤ profit costLaw v o := h.profit_nonneg

/-- Under the empty menu the buyer stays out. -/
example : IsBestResponse costLaw ∅ v o ↔ o = none := isBestResponse_empty

/-- Under a fixed price the buyer trades at that price or stays out. -/
example (h : IsBestResponse costLaw {p} v o) : o = none ∨ o = some p := by
  cases o with
  | none => exact Or.inl rfl
  | some q =>
    exact Or.inr (congrArg some (mem_singleton_iff.1 (Offer.some_mem_allowed.1 h.mem_allowed)))

/-- The seller accepts at a tie: a price equal to a certain cost is accepted for sure. -/
example (c : ℝ) :
    profit (⟨Measure.dirac c, inferInstance⟩ : ValueDistribution) v (some c) = v - c := by
  have h : cdf (Measure.dirac c) c = 1 := by
    rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
    simp
  change (v - c) * cdf (Measure.dirac c) c = v - c
  rw [h, mul_one]

/-! ### Integrability under a lower bound on costs -/

example (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), m ≤ c) :
    IntegrableOn (fun c ↦ v - c) (Iic p) (costLaw : Measure ℝ) :=
  integrableOn_gains_integrand hcost v p

example (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), m ≤ c) :
    Integrable (fun c ↦ max (v - c) 0) (costLaw : Measure ℝ) :=
  BuyerOffer.integrable_firstBestGains_integrand hcost v

/-! ### Two-cost sellers -/

example (hc : c₁ ≠ c₂) (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂) :
    cdf (costLaw : Measure ℝ) p =
      (if c₁ ≤ p then (costLaw : Measure ℝ).real {c₁} else 0) +
        if c₂ ≤ p then (costLaw : Measure ℝ).real {c₂} else 0 :=
  cdf_of_ae_eq_or_eq hc hcost p

example (hc : c₁ ≠ c₂) (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂) :
    gains costLaw v (some p) =
      (if c₁ ≤ p then (costLaw : Measure ℝ).real {c₁} * (v - c₁) else 0) +
        if c₂ ≤ p then (costLaw : Measure ℝ).real {c₂} * (v - c₂) else 0 :=
  gains_some_of_ae_eq_or_eq hc hcost v p

example (hc : c₁ ≠ c₂) (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂) :
    BuyerOffer.firstBestGains costLaw v =
      (costLaw : Measure ℝ).real {c₁} * max (v - c₁) 0 +
        (costLaw : Measure ℝ).real {c₂} * max (v - c₂) 0 :=
  firstBestGains_of_ae_eq_or_eq hc hcost v

/-- The two-thirds bound at one value of the buyer. -/
example (hc : c₁ < c₂) (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂)
    (hL : IsBestResponse costLaw (Ici c₁) v oL) (hH : IsBestResponse costLaw (Ici c₂) v oH) :
    2 * BuyerOffer.firstBestGains costLaw v ≤ 2 * gains costLaw v oL + gains costLaw v oH :=
  two_mul_firstBestGains_le hc hcost v hL hH

/-- The same bound in expectation, with best responses for almost every value. -/
example (hc : c₁ < c₂) (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂)
    (hL : ∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici c₁) v (σL v))
    (hH : ∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici c₂) v (σH v))
    (h₀ : Integrable (BuyerOffer.firstBestGains costLaw) (valueLaw : Measure ℝ))
    (h₁ : Integrable (fun v ↦ gains costLaw v (σL v)) (valueLaw : Measure ℝ))
    (h₂ : Integrable (fun v ↦ gains costLaw v (σH v)) (valueLaw : Measure ℝ)) :
    2 * ∫ v, BuyerOffer.firstBestGains costLaw v ∂(valueLaw : Measure ℝ) ≤
      2 * ∫ v, gains costLaw v (σL v) ∂(valueLaw : Measure ℝ) +
        ∫ v, gains costLaw v (σH v) ∂(valueLaw : Measure ℝ) :=
  two_mul_integral_firstBestGains_le valueLaw hc hcost hL hH h₀ h₁ h₂

/-- The two-thirds bound for the better of the two reserves. -/
example (hc : c₁ < c₂) (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂)
    (hL : ∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici c₁) v (σL v))
    (hH : ∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici c₂) v (σH v))
    (h₀ : Integrable (BuyerOffer.firstBestGains costLaw) (valueLaw : Measure ℝ))
    (h₁ : Integrable (fun v ↦ gains costLaw v (σL v)) (valueLaw : Measure ℝ))
    (h₂ : Integrable (fun v ↦ gains costLaw v (σH v)) (valueLaw : Measure ℝ)) :
    2 / 3 * ∫ v, BuyerOffer.firstBestGains costLaw v ∂(valueLaw : Measure ℝ) ≤
      max (∫ v, gains costLaw v (σL v) ∂(valueLaw : Measure ℝ))
        (∫ v, gains costLaw v (σH v) ∂(valueLaw : Measure ℝ)) :=
  two_thirds_mul_firstBestGains_le_max valueLaw hc hcost hL hH h₀ h₁ h₂

/-- Best responses at every value give best responses for almost every value. -/
example (hc : c₁ < c₂) (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂)
    (hL : ∀ v, IsBestResponse costLaw (Ici c₁) v (σL v))
    (hH : ∀ v, IsBestResponse costLaw (Ici c₂) v (σH v))
    (h₀ : Integrable (BuyerOffer.firstBestGains costLaw) (valueLaw : Measure ℝ))
    (h₁ : Integrable (fun v ↦ gains costLaw v (σL v)) (valueLaw : Measure ℝ))
    (h₂ : Integrable (fun v ↦ gains costLaw v (σH v)) (valueLaw : Measure ℝ)) :
    2 / 3 * ∫ v, BuyerOffer.firstBestGains costLaw v ∂(valueLaw : Measure ℝ) ≤
      max (∫ v, gains costLaw v (σL v) ∂(valueLaw : Measure ℝ))
        (∫ v, gains costLaw v (σH v) ∂(valueLaw : Measure ℝ)) :=
  two_thirds_mul_firstBestGains_le_max valueLaw hc hcost (ae_of_all _ hL) (ae_of_all _ hH)
    h₀ h₁ h₂
