/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.Fertility

/-!
# Income, time cost and fertility at fixed schooling

Comparative statics of the household problem in Galor and Weil (2000), Proposition 1,
[DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
Potential income strictly raises fertility up to the exact cutoff. Above it the time
share is constant. Changing the time cost at fixed quality changes the number of
children while preserving total child-rearing time.
-/

@[expose] public section

namespace MathEconLibExamples.Macroeconomics.GalorWeil
namespace Fertility

private lemma cutoff_le_iff (F : Fertility) (hγ : F.γ < 1) {z : ℝ}
    (hz : 0 < z) : F.c / (1 - F.γ) ≤ z ↔ F.γ ≤ 1 - F.c / z := by
  rw [div_le_iff₀ (sub_pos.mpr hγ)]
  constructor
  · intro h
    have hd : F.c / z ≤ 1 - F.γ :=
      (div_le_iff₀ hz).mpr (by nlinarith)
    linarith
  · intro h
    have hd : F.c / z ≤ 1 - F.γ := by linarith
    have hm := (div_le_iff₀ hz).mp hd
    nlinarith

/-- Fertility reaches its unconstrained level exactly at and above the cutoff. -/
theorem quantity_saturated_iff (F : Fertility) (hF : F.Regular) {z : ℝ}
    (hz : 0 < z) :
    F.quantity z = F.γ / F.k ↔ F.c / (1 - F.γ) ≤ z := by
  unfold quantity Parent.childTime
  rw [div_left_inj₀ hF.2.2.2.ne', min_eq_left_iff]
  exact (cutoff_le_iff F hF.2.1 hz).symm

private lemma quantity_below_cutoff (F : Fertility) (hγ : F.γ < 1) {z : ℝ}
    (hz : 0 < z) (hcut : z ≤ F.c / (1 - F.γ)) :
    F.quantity z = (1 - F.c / z) / F.k := by
  have hc := (le_div_iff₀ (sub_pos.mpr hγ)).mp hcut
  have hd : 1 - F.γ ≤ F.c / z :=
    (le_div_iff₀ hz).mpr (by nlinarith)
  exact congrArg (fun t : ℝ ↦ t / F.k) (min_eq_right (by linarith))

/-- On the subsistence-constrained branch, income strictly raises fertility. -/
theorem quantity_strict_income (F : Fertility) (hF : F.Regular) {z₁ z₂ : ℝ}
    (hz₁ : F.c < z₁) (hzz : z₁ < z₂)
    (hz₂ : z₂ ≤ F.c / (1 - F.γ)) : F.quantity z₁ < F.quantity z₂ := by
  have hp₁ := hF.2.2.1.trans hz₁
  have hp₂ := hp₁.trans hzz
  rw [quantity_below_cutoff F hF.2.1 hp₁ (hzz.le.trans hz₂),
    quantity_below_cutoff F hF.2.1 hp₂ hz₂]
  apply (div_lt_div_iff_of_pos_right hF.2.2.2).mpr
  have hd : F.c / z₂ < F.c / z₁ := div_lt_div_of_pos_left hF.2.2.1 hp₁ hzz
  linarith

/-- At viable income, higher time cost per child strictly lowers fertility. -/
theorem quantity_strict_cost (F : Fertility) (hF : F.Regular) {z k₁ k₂ : ℝ}
    (hz : F.c < z) (hk₁ : 0 < k₁) (hkk : k₁ < k₂) :
    ({ F with k := k₂ } : Fertility).quantity z <
      ({ F with k := k₁ } : Fertility).quantity z := by
  have hs := Parent.childTime_pos hF.1 hF.2.2.1 hz
  exact div_lt_div_of_pos_left hs hk₁ hkk

/-- The chosen total child-rearing time is invariant to time cost per child. -/
theorem cost_times_quantity (F : Fertility) (hk : F.k ≠ 0) (z : ℝ) :
    F.k * F.quantity z = Parent.childTime F.γ F.c z := by
  unfold quantity
  exact mul_div_cancel₀ _ hk

end Fertility
end MathEconLibExamples.Macroeconomics.GalorWeil
