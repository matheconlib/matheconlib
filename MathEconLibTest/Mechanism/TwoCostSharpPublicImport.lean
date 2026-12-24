/-
Copyright (c) 2026 Saurav Bellam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Saurav Bellam
-/
module

public import MathEconLib

/-!
# Public-import pins for the sharpness of the two-thirds bound

These checks import only `MathEconLib`. They pin the sharpness statements for two-cost sellers,
apply the common-menu result to a fixed price, and combine the upper and lower bounds on one
instance.
-/

open MeasureTheory ProbabilityTheory Set
open MathEconLib MathEconLib.BilateralTrade MathEconLib.BilateralTrade.BuyerOffer

variable {ρ : ℝ}

/-! ### Statements -/

example (hρ : 2 / 3 < ρ) :
    ∃ costLaw valueLaw : ValueDistribution,
      (∀ᵐ c ∂(costLaw : Measure ℝ), c = 0 ∨ c = 1) ∧
      Integrable (firstBestGains costLaw) (valueLaw : Measure ℝ) ∧
      0 < ∫ v, firstBestGains costLaw v ∂(valueLaw : Measure ℝ) ∧
      ∀ (menu : Set ℝ) (σ : ℝ → Offer),
        (∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw menu v (σ v)) →
          Integrable (fun v ↦ gains costLaw v (σ v)) (valueLaw : Measure ℝ) ∧
          (∫ v, gains costLaw v (σ v) ∂(valueLaw : Measure ℝ)) ≤
            ρ * ∫ v, firstBestGains costLaw v ∂(valueLaw : Measure ℝ) :=
  exists_forall_menu_integral_gains_le hρ

example {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {costLaw valueLaw : ValueDistribution}
    (hcost : (costLaw : Measure ℝ) = bernoulliMeasure 0 1 ⟨ε, hε0.le, by linarith⟩)
    (hvalue : (valueLaw : Measure ℝ) =
      bernoulliMeasure ε (1 + ε - ε ^ 2) ⟨1 - ε, by linarith, by linarith⟩)
    (menu : Set ℝ) {σ : ℝ → Offer}
    (hσ : ∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw menu v (σ v)) :
    ∫ v, gains costLaw v (σ v) ∂(valueLaw : Measure ℝ) ≤ ε ^ 2 * (2 - ε ^ 2) :=
  integral_gains_le_of_bernoulli_laws hε0 hε1 hcost hvalue menu hσ

example (hρ : 2 / 3 < ρ) :
    ∃ costLaw valueLaw : ValueDistribution,
      (∀ᵐ c ∂(costLaw : Measure ℝ), c = 0 ∨ c = 1) ∧
      Integrable (firstBestGains costLaw) (valueLaw : Measure ℝ) ∧
      0 < ∫ v, firstBestGains costLaw v ∂(valueLaw : Measure ℝ) ∧
      ∀ (r : ℝ) (σ : ℝ → Offer),
        (∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici r) v (σ v)) →
          ∫ v, gains costLaw v (σ v) ∂(valueLaw : Measure ℝ) ≤
            ρ * ∫ v, firstBestGains costLaw v ∂(valueLaw : Measure ℝ) :=
  exists_forall_reserve_integral_gains_le hρ

example (hρ : 2 / 3 < ρ) :
    ∃ (costLaw valueLaw : ValueDistribution) (σL σH : ℝ → Offer),
      (∀ᵐ c ∂(costLaw : Measure ℝ), c = 0 ∨ c = 1) ∧
      (∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici 0) v (σL v)) ∧
      (∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici 1) v (σH v)) ∧
      Integrable (firstBestGains costLaw) (valueLaw : Measure ℝ) ∧
      Integrable (fun v ↦ gains costLaw v (σL v)) (valueLaw : Measure ℝ) ∧
      Integrable (fun v ↦ gains costLaw v (σH v)) (valueLaw : Measure ℝ) ∧
      max (∫ v, gains costLaw v (σL v) ∂(valueLaw : Measure ℝ))
          (∫ v, gains costLaw v (σH v) ∂(valueLaw : Measure ℝ)) <
        ρ * ∫ v, firstBestGains costLaw v ∂(valueLaw : Measure ℝ) :=
  exists_max_integral_gains_lt hρ

/-! ### Applications -/

/-- A fixed-price application of the common-menu upper bound. -/
example :
    ∃ costLaw valueLaw : ValueDistribution,
      (∀ᵐ c ∂(costLaw : Measure ℝ), c = 0 ∨ c = 1) ∧
      0 < ∫ v, firstBestGains costLaw v ∂(valueLaw : Measure ℝ) ∧
      ∃ σ : ℝ → Offer,
        (∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw {0} v (σ v)) ∧
        Integrable (fun v ↦ gains costLaw v (σ v)) (valueLaw : Measure ℝ) ∧
        (∫ v, gains costLaw v (σ v) ∂(valueLaw : Measure ℝ)) ≤
          668 / 1000 * ∫ v, firstBestGains costLaw v ∂(valueLaw : Measure ℝ) := by
  obtain ⟨costLaw, valueLaw, hcost, -, hpos, hmenu⟩ :=
    exists_forall_menu_integral_gains_le (ρ := 668 / 1000) (by norm_num)
  let σ : ℝ → Offer := fun v ↦ if 0 ≤ profit costLaw v (some 0) then some 0 else none
  have hσ : ∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw {0} v (σ v) :=
    Filter.Eventually.of_forall fun v ↦ by
      dsimp only [σ]
      split_ifs with h
      · refine isBestResponse_iff.2 ⟨Offer.some_mem_allowed.2 (by simp), fun o ho ↦ ?_⟩
        cases o with
        | none => simpa using h
        | some p =>
          have hp : p = 0 := mem_singleton_iff.1 (Offer.some_mem_allowed.1 ho)
          subst p
          exact le_rfl
      · refine isBestResponse_iff.2 ⟨Offer.none_mem_allowed _, fun o ho ↦ ?_⟩
        cases o with
        | none => exact le_rfl
        | some p =>
          have hp : p = 0 := mem_singleton_iff.1 (Offer.some_mem_allowed.1 ho)
          subst p
          simpa using (le_of_not_ge h)
  exact ⟨costLaw, valueLaw, hcost, hpos, σ, hσ, hmenu {0} σ hσ⟩

/-- Some two-cost instance leaves every reserve at most `0.668` of the first best. -/
example :
    ∃ costLaw valueLaw : ValueDistribution,
      0 < ∫ v, firstBestGains costLaw v ∂(valueLaw : Measure ℝ) ∧
      ∀ (r : ℝ) (σ : ℝ → Offer),
        (∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici r) v (σ v)) →
          ∫ v, gains costLaw v (σ v) ∂(valueLaw : Measure ℝ) ≤
            668 / 1000 * ∫ v, firstBestGains costLaw v ∂(valueLaw : Measure ℝ) := by
  obtain ⟨costLaw, valueLaw, -, -, hpos, h⟩ :=
    exists_forall_reserve_integral_gains_le (ρ := 668 / 1000) (by norm_num)
  exact ⟨costLaw, valueLaw, hpos, h⟩

/-- The lower and the upper bound on one instance: the better of the two reserves obtains at
least two thirds of the first best and less than `ρ` times it. -/
example (hρ : 2 / 3 < ρ) :
    ∃ (costLaw valueLaw : ValueDistribution) (σL σH : ℝ → Offer),
      2 / 3 * ∫ v, firstBestGains costLaw v ∂(valueLaw : Measure ℝ) ≤
        max (∫ v, gains costLaw v (σL v) ∂(valueLaw : Measure ℝ))
          (∫ v, gains costLaw v (σH v) ∂(valueLaw : Measure ℝ)) ∧
      max (∫ v, gains costLaw v (σL v) ∂(valueLaw : Measure ℝ))
          (∫ v, gains costLaw v (σH v) ∂(valueLaw : Measure ℝ)) <
        ρ * ∫ v, firstBestGains costLaw v ∂(valueLaw : Measure ℝ) := by
  obtain ⟨costLaw, valueLaw, σL, σH, hcost, hL, hH, h₀, h₁, h₂, hlt⟩ :=
    exists_max_integral_gains_lt hρ
  exact ⟨costLaw, valueLaw, σL, σH,
    two_thirds_mul_firstBestGains_le_max valueLaw zero_lt_one hcost hL hH h₀ h₁ h₂, hlt⟩

/-- The two-thirds bound is false with any constant above `2 / 3`. -/
example (hρ : 2 / 3 < ρ) :
    ¬ ∀ (costLaw valueLaw : ValueDistribution) (σL σH : ℝ → Offer),
      (∀ᵐ c ∂(costLaw : Measure ℝ), c = 0 ∨ c = 1) →
      (∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici 0) v (σL v)) →
      (∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici 1) v (σH v)) →
      Integrable (firstBestGains costLaw) (valueLaw : Measure ℝ) →
      Integrable (fun v ↦ gains costLaw v (σL v)) (valueLaw : Measure ℝ) →
      Integrable (fun v ↦ gains costLaw v (σH v)) (valueLaw : Measure ℝ) →
      ρ * ∫ v, firstBestGains costLaw v ∂(valueLaw : Measure ℝ) ≤
        max (∫ v, gains costLaw v (σL v) ∂(valueLaw : Measure ℝ))
          (∫ v, gains costLaw v (σH v) ∂(valueLaw : Measure ℝ)) := by
  intro h
  obtain ⟨costLaw, valueLaw, σL, σH, hcost, hL, hH, h₀, h₁, h₂, hlt⟩ :=
    exists_max_integral_gains_lt hρ
  exact absurd (h costLaw valueLaw σL σH hcost hL hH h₀ h₁ h₂) (not_le.2 hlt)
