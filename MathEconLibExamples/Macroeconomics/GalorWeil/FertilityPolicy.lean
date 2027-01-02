/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.Fertility

/-!
# Income, time cost and fertility at fixed schooling

These results assume `0 < γ < 1`, a positive subsistence floor and time cost,
and positive potential parental earnings. Interpreting the candidate as an optimum
also requires positive earnings per child, as in `Fertility.isChoice_iff`.

The income comparison is the fixed-schooling quantity comparison in Galor and
Weil (2000), Proposition 1(b–c). Income strictly raises fertility above subsistence
up to the exact cutoff; at and above it the time share is constant. The cost
comparison follows from holding schooling fixed: at income strictly above
subsistence, higher time cost per child strictly lowers fertility. At the floor
both quantities are zero. Total candidate child-rearing time is unchanged.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From
Malthusian Stagnation to the Demographic Transition and Beyond*,
*American Economic Review* **90**(4), 806–828, Proposition 1(b–c).
[DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

namespace MathEconLib.Examples.Macroeconomics.GalorWeil
namespace Fertility

private lemma cutoff_le_iff (F : Fertility) (hγ : F.γ < 1) {z : ℝ}
    (hz : 0 < z) : F.c / (1 - F.γ) ≤ z ↔ F.γ ≤ 1 - F.c / z := by
  rw [le_sub_comm, div_le_iff₀ (sub_pos.mpr hγ), div_le_iff₀ hz, mul_comm z]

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

/-- On the subsistence-constrained branch, fertility strictly rises from the floor to the cutoff. -/
theorem quantity_strict_income_from_floor (F : Fertility) (hF : F.Regular) {z₁ z₂ : ℝ}
    (hz₁ : F.c ≤ z₁) (hzz : z₁ < z₂)
    (hz₂ : z₂ ≤ F.c / (1 - F.γ)) : F.quantity z₁ < F.quantity z₂ := by
  have hp₁ := hF.2.2.1.trans_le hz₁
  have hp₂ := hp₁.trans hzz
  rw [quantity_below_cutoff F hF.2.1 hp₁ (hzz.le.trans hz₂),
    quantity_below_cutoff F hF.2.1 hp₂ hz₂]
  apply (div_lt_div_iff_of_pos_right hF.2.2.2).mpr
  have hd : F.c / z₂ < F.c / z₁ := div_lt_div_of_pos_left hF.2.2.1 hp₁ hzz
  linarith

/-- On the subsistence-constrained branch, income strictly raises fertility. -/
theorem quantity_strict_income (F : Fertility) (hF : F.Regular) {z₁ z₂ : ℝ}
    (hz₁ : F.c < z₁) (hzz : z₁ < z₂)
    (hz₂ : z₂ ≤ F.c / (1 - F.γ)) : F.quantity z₁ < F.quantity z₂ :=
  F.quantity_strict_income_from_floor hF hz₁.le hzz hz₂

/-- At income strictly above subsistence, higher time cost per child strictly lowers fertility. -/
theorem quantity_strict_cost (F : Fertility) (hF : F.Regular) {z k₁ k₂ : ℝ}
    (hz : F.c < z) (hk₁ : 0 < k₁) (hkk : k₁ < k₂) :
    ({ F with k := k₂ } : Fertility).quantity z <
      ({ F with k := k₁ } : Fertility).quantity z := by
  have hs := Parent.childTime_pos hF.1 hF.2.2.1 hz
  exact div_lt_div_of_pos_left hs hk₁ hkk

/-- Multiplying candidate fertility by its time cost recovers the candidate time share. -/
theorem cost_times_quantity (F : Fertility) (hk : F.k ≠ 0) (z : ℝ) :
    F.k * F.quantity z = Parent.childTime F.γ F.c z := by
  unfold quantity
  exact mul_div_cancel₀ _ hk

end Fertility
end MathEconLib.Examples.Macroeconomics.GalorWeil
