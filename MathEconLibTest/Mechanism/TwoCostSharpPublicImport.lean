/-
Copyright (c) 2026 Saurav Bellam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Saurav Bellam
-/
module

public import MathEconLib

/-!
# Public-import pins for the sharpness of the two-thirds bound

These checks import only `MathEconLib`. They pin the two sharpness statements for two-cost
sellers, and apply them: the lower and the upper bound hold together on one instance, and the
two-thirds bound fails with every larger constant.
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
      ∀ (r : ℝ) (σ : ℝ → Offer),
        (∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici r) v (σ v)) →
          Integrable (fun v ↦ gains costLaw v (σ v)) (valueLaw : Measure ℝ) ∧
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
  exact ⟨costLaw, valueLaw, hpos, fun r σ hσ ↦ (h r σ hσ).2⟩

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
