/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

public import MathEconLib

/-!
# Public-import checks for a reserve robust to tie-breaking

At value one and certain cost zero, staying out is optimal under reserve one. This forces
the uniform guarantee to hold under reserve zero.
-/

open MeasureTheory ProbabilityTheory Set
open MathEconLib MathEconLib.BilateralTrade MathEconLib.BilateralTrade.BuyerOffer

variable {costLaw valueLaw : ValueDistribution} {c₁ c₂ : ℝ} {σL σH : ℝ → Offer}

example (hc : c₁ < c₂)
    (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂)
    (hL : ∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici c₁) v (σL v))
    (hH : ∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici c₂) v (σH v))
    (h₀ : Integrable (BuyerOffer.firstBestGains costLaw) (valueLaw : Measure ℝ))
    (h₁ : Integrable (fun v ↦ gains costLaw v (σL v)) (valueLaw : Measure ℝ))
    (h₂ : Integrable (fun v ↦ gains costLaw v (σH v)) (valueLaw : Measure ℝ)) :
    ∃ r ∈ ({c₁, c₂} : Set ℝ),
      (∃ σ : ℝ → Offer, (∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici r) v (σ v)) ∧
        Integrable (fun v ↦ gains costLaw v (σ v)) (valueLaw : Measure ℝ)) ∧
      ∀ σ : ℝ → Offer,
      (∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici r) v (σ v)) →
      Integrable (fun v ↦ gains costLaw v (σ v)) (valueLaw : Measure ℝ) →
      2 / 3 * ∫ v, BuyerOffer.firstBestGains costLaw v ∂(valueLaw : Measure ℝ) ≤
        ∫ v, gains costLaw v (σ v) ∂(valueLaw : Measure ℝ) :=
  exists_reserve_forall_bestResponses valueLaw hc hcost hL hH h₀ h₁ h₂

/-- Even if the buyer may stay out at the high reserve, the chosen reserve covers every
best response. Here the low reserve must work. -/
example :
    let δ₀ : ValueDistribution := ⟨Measure.dirac 0, inferInstance⟩
    ∀ o : Offer, IsBestResponse δ₀ (Ici 0) 1 o → 2 / 3 ≤ gains δ₀ 1 o := by
  intro δ₀
  let δ₁ : ValueDistribution := ⟨Measure.dirac 1, inferInstance⟩
  have hcost : ∀ᵐ c ∂(Measure.dirac (0 : ℝ)), c = 0 ∨ c = 1 := by simp [ae_dirac_eq]
  have hbid : IsBestResponse δ₀ (Ici 0) 1 (some 0) := by
    have hF (p : ℝ) (hp : 0 ≤ p) : cdf (Measure.dirac (0 : ℝ)) p = 1 := by
      rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
      simp [hp]
    refine isBestResponse_iff.mpr ⟨by simp, ?_⟩
    rintro (_ | p) hp
    · change 0 ≤ (1 - 0) * cdf (Measure.dirac (0 : ℝ)) 0
      simp [hF 0 le_rfl]
    have hp' : 0 ≤ p := Offer.some_mem_allowed.mp hp
    change (1 - p) * cdf (Measure.dirac (0 : ℝ)) p ≤ (1 - 0) * cdf (Measure.dirac (0 : ℝ)) 0
    rw [hF p hp', hF 0 le_rfl, mul_one, mul_one]
    exact sub_le_sub_left hp' _
  have hout : IsBestResponse δ₀ (Ici 1) 1 none := by
    refine isBestResponse_iff.mpr ⟨Offer.none_mem_allowed _, ?_⟩
    rintro (_ | p) hp
    · exact le_rfl
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Offer.some_mem_allowed.mp hp))
      (cdf_nonneg _ _)
  have ha {r : ℝ} {o : Offer} (h : IsBestResponse δ₀ (Ici r) 1 o) :
      ∀ᵐ v ∂(Measure.dirac (1 : ℝ)), IsBestResponse δ₀ (Ici r) v o := by
    simpa only [ae_dirac_eq, Filter.eventually_pure] using h
  have hi (f : ℝ → ℝ) : Integrable f (Measure.dirac (1 : ℝ)) := integrable_dirac (by simp)
  obtain ⟨r, hr, _, hall⟩ := exists_reserve_forall_bestResponses (costLaw := δ₀) δ₁
    (σL := fun _ ↦ some 0) (σH := fun _ ↦ none) zero_lt_one hcost (ha hbid) (ha hout)
    (hi _) (hi _) (hi _)
  rcases (show r = 0 ∨ r = 1 by simpa using hr) with rfl | rfl
  · intro o ho
    simpa [δ₀, δ₁, BuyerOffer.firstBestGains] using hall (fun _ ↦ o) (ha ho) (hi _)
  · have h := hall (fun _ ↦ none) (ha hout) (hi _)
    norm_num [δ₀, δ₁, BuyerOffer.firstBestGains, gains] at h
