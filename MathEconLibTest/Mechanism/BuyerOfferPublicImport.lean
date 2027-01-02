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
the empty menu, a fixed price, the seller's acceptance at a tie, integrability under a lower
bound on costs, and the buyer's tie between naming the high reserve and staying out. The last
section pins the refinement at a fixed mass of the low cost and applies it at the masses `0` and
`1 / 2`.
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

example : firstBestGains costLaw v = ∫ c, max (v - c) 0 ∂(costLaw : Measure ℝ) := rfl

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

/-- Under a fixed price, every best response either names that price or stays out. -/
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
  integrable_firstBestGains_integrand hcost v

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
    firstBestGains costLaw v =
      (costLaw : Measure ℝ).real {c₁} * max (v - c₁) 0 +
        (costLaw : Measure ℝ).real {c₂} * max (v - c₂) 0 :=
  firstBestGains_of_ae_eq_or_eq hc hcost v

/-- The two-thirds bound at one value of the buyer. -/
example (hc : c₁ < c₂) (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂)
    (hL : IsBestResponse costLaw (Ici c₁) v oL) (hH : IsBestResponse costLaw (Ici c₂) v oH) :
    2 * firstBestGains costLaw v ≤ 2 * gains costLaw v oL + gains costLaw v oH :=
  two_mul_firstBestGains_le hc hcost v hL hH

/-! ### The buyer's tie at the high reserve

Under the reserve `c₂`, the buyer with value `c₂` earns zero from naming the reserve and zero from
staying out, and nothing else earns more. So both are best responses, against any cost law. Under
a two-cost law with positive mass at `c₁`, naming `c₂` yields positive gains from trading with the
low-cost seller. Staying out yields zero. The two-thirds bound at that value holds with either. -/

public section

namespace MathEconLibTest.Mechanism.BuyerOfferPublicImport

/-- No offer at or above the reserve `c₂` earns a positive profit at the value `c₂`. -/
theorem profit_le_zero_at_reserve (costLaw : ValueDistribution) (c₂ : ℝ) {o : Offer}
    (ho : o ∈ Offer.allowed (Ici c₂)) : profit costLaw c₂ o ≤ 0 := by
  cases o with
  | none => exact le_rfl
  | some p =>
    rw [profit_some]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (Offer.some_mem_allowed.1 ho))
      (cdf_nonneg _ _)

/-- Staying out is a best response at `v = c₂` under the reserve `c₂`. -/
theorem isBestResponse_none_at_reserve (costLaw : ValueDistribution) (c₂ : ℝ) :
    IsBestResponse costLaw (Ici c₂) c₂ none :=
  isBestResponse_iff.2
    ⟨Offer.none_mem_allowed _, fun _ ho ↦ profit_le_zero_at_reserve costLaw c₂ ho⟩

/-- Naming the reserve is a best response there too. -/
theorem isBestResponse_some_at_reserve (costLaw : ValueDistribution) (c₂ : ℝ) :
    IsBestResponse costLaw (Ici c₂) c₂ (some c₂) := by
  refine isBestResponse_iff.2 ⟨Offer.some_mem_allowed.2 self_mem_Ici, fun o ho ↦ ?_⟩
  rw [profit_some, sub_self, zero_mul]
  exact profit_le_zero_at_reserve costLaw c₂ ho

end MathEconLibTest.Mechanism.BuyerOfferPublicImport

end

/-- Against a two-cost seller the two offers have different gains whenever the low cost has
positive probability. -/
example (hc : c₁ < c₂) (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂) :
    gains costLaw c₂ none = 0 ∧
      gains costLaw c₂ (some c₂) = (costLaw : Measure ℝ).real {c₁} * (c₂ - c₁) := by
  refine ⟨rfl, ?_⟩
  rw [gains_some_of_ae_eq_or_eq hc.ne hcost, ite_eq_left hc.le, ite_eq_left le_rfl, sub_self,
    mul_zero, add_zero]

/-- The two-thirds bound at `v = c₂` when the buyer stays out under the high reserve, for every
best response `oL` under the low reserve. -/
example (hc : c₁ < c₂) (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂)
    (hL : IsBestResponse costLaw (Ici c₁) c₂ oL) :
    2 * firstBestGains costLaw c₂ ≤ 2 * gains costLaw c₂ oL + gains costLaw c₂ none :=
  two_mul_firstBestGains_le hc hcost c₂ hL
    (MathEconLibTest.Mechanism.BuyerOfferPublicImport.isBestResponse_none_at_reserve costLaw c₂)

/-- The same bound when she names the high reserve instead. -/
example (hc : c₁ < c₂) (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂)
    (hL : IsBestResponse costLaw (Ici c₁) c₂ oL) :
    2 * firstBestGains costLaw c₂ ≤ 2 * gains costLaw c₂ oL + gains costLaw c₂ (some c₂) :=
  two_mul_firstBestGains_le hc hcost c₂ hL
    (MathEconLibTest.Mechanism.BuyerOfferPublicImport.isBestResponse_some_at_reserve costLaw c₂)

/-- The same bound in expectation, with best responses for almost every value. -/
example (hc : c₁ < c₂) (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂)
    (hL : ∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici c₁) v (σL v))
    (hH : ∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici c₂) v (σH v))
    (h₀ : Integrable (firstBestGains costLaw) (valueLaw : Measure ℝ))
    (h₁ : Integrable (fun v ↦ gains costLaw v (σL v)) (valueLaw : Measure ℝ))
    (h₂ : Integrable (fun v ↦ gains costLaw v (σH v)) (valueLaw : Measure ℝ)) :
    2 * ∫ v, firstBestGains costLaw v ∂(valueLaw : Measure ℝ) ≤
      2 * ∫ v, gains costLaw v (σL v) ∂(valueLaw : Measure ℝ) +
        ∫ v, gains costLaw v (σH v) ∂(valueLaw : Measure ℝ) :=
  two_mul_integral_firstBestGains_le valueLaw hc hcost hL hH h₀ h₁ h₂

/-- The two-thirds bound for the better of the two reserves. -/
example (hc : c₁ < c₂) (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂)
    (hL : ∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici c₁) v (σL v))
    (hH : ∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici c₂) v (σH v))
    (h₀ : Integrable (firstBestGains costLaw) (valueLaw : Measure ℝ))
    (h₁ : Integrable (fun v ↦ gains costLaw v (σL v)) (valueLaw : Measure ℝ))
    (h₂ : Integrable (fun v ↦ gains costLaw v (σH v)) (valueLaw : Measure ℝ)) :
    2 / 3 * ∫ v, firstBestGains costLaw v ∂(valueLaw : Measure ℝ) ≤
      max (∫ v, gains costLaw v (σL v) ∂(valueLaw : Measure ℝ))
        (∫ v, gains costLaw v (σH v) ∂(valueLaw : Measure ℝ)) :=
  two_thirds_mul_firstBestGains_le_max valueLaw hc hcost hL hH h₀ h₁ h₂

/-- Best responses at every value give best responses for almost every value. -/
example (hc : c₁ < c₂) (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂)
    (hL : ∀ v, IsBestResponse costLaw (Ici c₁) v (σL v))
    (hH : ∀ v, IsBestResponse costLaw (Ici c₂) v (σH v))
    (h₀ : Integrable (firstBestGains costLaw) (valueLaw : Measure ℝ))
    (h₁ : Integrable (fun v ↦ gains costLaw v (σL v)) (valueLaw : Measure ℝ))
    (h₂ : Integrable (fun v ↦ gains costLaw v (σH v)) (valueLaw : Measure ℝ)) :
    2 / 3 * ∫ v, firstBestGains costLaw v ∂(valueLaw : Measure ℝ) ≤
      max (∫ v, gains costLaw v (σL v) ∂(valueLaw : Measure ℝ))
        (∫ v, gains costLaw v (σH v) ∂(valueLaw : Measure ℝ)) :=
  two_thirds_mul_firstBestGains_le_max valueLaw hc hcost (ae_of_all _ hL) (ae_of_all _ hH)
    h₀ h₁ h₂

/-! ### A fixed mass of the low cost -/

example (hc : c₁ ≠ c₂) (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂) :
    (costLaw : Measure ℝ).real {c₁} + (costLaw : Measure ℝ).real {c₂} = 1 :=
  real_singleton_add_real_singleton_of_ae_eq_or_eq hc hcost

/-- The weighted bound at one value of the buyer. -/
example (hc : c₁ < c₂) (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂)
    (hL : IsBestResponse costLaw (Ici c₁) v oL) (hH : IsBestResponse costLaw (Ici c₂) v oH) :
    (2 - (costLaw : Measure ℝ).real {c₁}) * firstBestGains costLaw v ≤
      (2 - (costLaw : Measure ℝ).real {c₁}) * gains costLaw v oL +
        (1 - (costLaw : Measure ℝ).real {c₁}) * gains costLaw v oH :=
  two_sub_mul_firstBestGains_le hc hcost v hL hH

/-- The weighted bound in expectation. -/
example (hc : c₁ < c₂) (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂)
    (hL : ∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici c₁) v (σL v))
    (hH : ∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici c₂) v (σH v))
    (h₀ : Integrable (firstBestGains costLaw) (valueLaw : Measure ℝ))
    (h₁ : Integrable (fun v ↦ gains costLaw v (σL v)) (valueLaw : Measure ℝ))
    (h₂ : Integrable (fun v ↦ gains costLaw v (σH v)) (valueLaw : Measure ℝ)) :
    (2 - (costLaw : Measure ℝ).real {c₁}) *
        ∫ v, firstBestGains costLaw v ∂(valueLaw : Measure ℝ) ≤
      (2 - (costLaw : Measure ℝ).real {c₁}) *
          ∫ v, gains costLaw v (σL v) ∂(valueLaw : Measure ℝ) +
        (1 - (costLaw : Measure ℝ).real {c₁}) *
          ∫ v, gains costLaw v (σH v) ∂(valueLaw : Measure ℝ) :=
  two_sub_mul_integral_firstBestGains_le valueLaw hc hcost hL hH h₀ h₁ h₂

/-- The guarantee of the better reserve when the low cost has a given mass. -/
example (hc : c₁ < c₂) (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂)
    (hL : ∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici c₁) v (σL v))
    (hH : ∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici c₂) v (σH v))
    (h₀ : Integrable (firstBestGains costLaw) (valueLaw : Measure ℝ))
    (h₁ : Integrable (fun v ↦ gains costLaw v (σL v)) (valueLaw : Measure ℝ))
    (h₂ : Integrable (fun v ↦ gains costLaw v (σH v)) (valueLaw : Measure ℝ)) :
    (2 - (costLaw : Measure ℝ).real {c₁}) / (3 - 2 * (costLaw : Measure ℝ).real {c₁}) *
        ∫ v, firstBestGains costLaw v ∂(valueLaw : Measure ℝ) ≤
      max (∫ v, gains costLaw v (σL v) ∂(valueLaw : Measure ℝ))
        (∫ v, gains costLaw v (σH v) ∂(valueLaw : Measure ℝ)) :=
  two_sub_div_mul_firstBestGains_le_max valueLaw hc hcost hL hH h₀ h₁ h₂

/-- With equally likely costs, the better reserve obtains three quarters of the first best. -/
example (hc : c₁ < c₂) (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂)
    (hα : (costLaw : Measure ℝ).real {c₁} = 1 / 2)
    (hL : ∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici c₁) v (σL v))
    (hH : ∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici c₂) v (σH v))
    (h₀ : Integrable (firstBestGains costLaw) (valueLaw : Measure ℝ))
    (h₁ : Integrable (fun v ↦ gains costLaw v (σL v)) (valueLaw : Measure ℝ))
    (h₂ : Integrable (fun v ↦ gains costLaw v (σH v)) (valueLaw : Measure ℝ)) :
    3 / 4 * ∫ v, firstBestGains costLaw v ∂(valueLaw : Measure ℝ) ≤
      max (∫ v, gains costLaw v (σL v) ∂(valueLaw : Measure ℝ))
        (∫ v, gains costLaw v (σH v) ∂(valueLaw : Measure ℝ)) := by
  have h := two_sub_div_mul_firstBestGains_le_max valueLaw hc hcost hL hH h₀ h₁ h₂
  rwa [hα, show (2 - (1 / 2 : ℝ)) / (3 - 2 * (1 / 2)) = 3 / 4 by norm_num] at h

/-- When the low cost has mass zero, the fraction is the two thirds of the uniform bound. -/
example (hc : c₁ < c₂) (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂)
    (hα : (costLaw : Measure ℝ).real {c₁} = 0)
    (hL : ∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici c₁) v (σL v))
    (hH : ∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici c₂) v (σH v))
    (h₀ : Integrable (firstBestGains costLaw) (valueLaw : Measure ℝ))
    (h₁ : Integrable (fun v ↦ gains costLaw v (σL v)) (valueLaw : Measure ℝ))
    (h₂ : Integrable (fun v ↦ gains costLaw v (σH v)) (valueLaw : Measure ℝ)) :
    2 / 3 * ∫ v, firstBestGains costLaw v ∂(valueLaw : Measure ℝ) ≤
      max (∫ v, gains costLaw v (σL v) ∂(valueLaw : Measure ℝ))
        (∫ v, gains costLaw v (σH v) ∂(valueLaw : Measure ℝ)) := by
  have h := two_sub_div_mul_firstBestGains_le_max valueLaw hc hcost hL hH h₀ h₁ h₂
  rwa [hα, show (2 - (0 : ℝ)) / (3 - 2 * 0) = 2 / 3 by norm_num] at h
