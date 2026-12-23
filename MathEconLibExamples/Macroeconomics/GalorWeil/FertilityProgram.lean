/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Optimization.Basic
public import MathEconLibExamples.Macroeconomics.GalorWeil.Fertility

import MathEconLib.ComparativeStatics.MilgromShannon
import Mathlib.Tactic.Linarith

/-!
# Fixed-schooling fertility as a constrained program

The household chooses a nonnegative quantity of children, subject to the subsistence
floor on own consumption. The solutions of the constrained program are exactly the
household's global choices. With schooling fixed and income at or above subsistence,
the feasible intervals expand with income and utility ranks quantities independently
of income on each interval. Milgrom and Shannon's theorem then gives weak income
monotonicity of the unique optimal quantity.

## References

* Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From
  Malthusian Stagnation to the Demographic Transition and Beyond*, Section I.
  [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
* Paul Milgrom and Chris Shannon (1994), *Monotone Comparative Statics*, Theorem 4.
  [DOI: 10.2307/2951479](https://doi.org/10.2307/2951479).
-/

@[expose] public section

namespace MathEconLib.Examples.Macroeconomics.GalorWeil.FertilityProgram

open MathEconLibExamples.Macroeconomics.GalorWeil (Fertility)
open MathEconLib.Choice MathEconLib.ComparativeStatics MathEconLib.Optimization
open MathEconLib.Preferences Set

/-- The fertility program at full-time earnings `z` and earnings per child `b`.
The two inequalities enforce nonnegative fertility and consumption at least `F.c`. -/
noncomputable def program (F : Fertility) (z b : ℝ) : ConstrainedProgram ℝ Bool Empty where
  objective := F.utility z b
  ineq i n := match i with
    | false => n
    | true => z * (1 - n * F.k) - F.c
  eq j := j.elim

/-- Feasibility in the constrained program is feasibility in the household problem. -/
theorem mem_feasible_iff (F : Fertility) (z b n : ℝ) :
    n ∈ (program F z b).feasible ↔ F.Feasible z n := by
  constructor
  · intro h
    exact ⟨h.1 false, sub_nonneg.mp (h.1 true)⟩
  · intro h
    refine ⟨?_, fun j ↦ j.elim⟩
    intro i
    cases i
    · exact h.1
    · exact sub_nonneg.mpr h.2

/-- Global solutions of the program are the household's global fertility choices. -/
theorem mem_solutions_iff_isChoice (F : Fertility) (z b n : ℝ) :
    n ∈ (program F z b).solutions ↔ F.IsChoice z b n := by
  simp only [ConstrainedProgram.mem_solutions_iff, isMaxOn_iff, mem_feasible_iff]
  rfl

/-- There are no solutions below subsistence and exactly one at every viable income. -/
theorem mem_solutions_iff {F : Fertility} {z b n : ℝ} (hF : F.Regular)
    (hz : 0 < z) (hb : 0 < b) :
    n ∈ (program F z b).solutions ↔ F.c ≤ z ∧ n = F.quantity z :=
  (mem_solutions_iff_isChoice F z b n).trans (Fertility.isChoice_iff hF hz hb)

private noncomputable def feasibleQuantities (F : Fertility) (z : ℝ) : Set ℝ :=
  Icc 0 ((1 - F.c / z) / F.k)

private theorem feasible_iff_mem_quantities {F : Fertility} {z n : ℝ}
    (hz : 0 < z) (hk : 0 < F.k) : F.Feasible z n ↔ n ∈ feasibleQuantities F z := by
  constructor
  · intro h
    exact ⟨h.1, (le_div_iff₀ hk).mpr (Fertility.feasible_time_le hz h)⟩
  · intro h
    have ht : n * F.k ≤ 1 - F.c / z := (le_div_iff₀ hk).mp h.2
    have hc : F.c / z ≤ 1 - n * F.k := by linarith
    exact ⟨h.1, by simpa [mul_comm] using (div_le_iff₀ hz).mp hc⟩

private noncomputable def quantityUtility (F : Fertility) (n : ℝ) : ℝ :=
  (1 - n * F.k) ^ (1 - F.γ) * n ^ F.γ

private theorem utility_eq_scale {F : Fertility} {z n : ℝ} (hc : 0 < F.c)
    (hz : 0 < z) (hn : F.Feasible z n) :
    F.utility z 1 n = z ^ (1 - F.γ) * quantityUtility F n := by
  have hwork := nonneg_of_mul_nonneg_right (hc.le.trans hn.2) hz
  simp only [Fertility.utility, one_mul, quantityUtility, Real.mul_rpow hz.le hwork, mul_assoc]

private theorem maximizers_eq_singleton {F : Fertility} (hF : F.Regular)
    (z : Ici F.c) :
    maximizers (Preference.ofUtility (quantityUtility F)) (feasibleQuantities F z) =
      {F.quantity z} := by
  have hz : 0 < (z : ℝ) := hF.2.2.1.trans_le z.property
  have hmem (n : ℝ) :
      n ∈ maximizers (Preference.ofUtility (quantityUtility F)) (feasibleQuantities F z) ↔
        n ∈ (program F z 1).solutions := by
    rw [mem_solutions_iff_isChoice]
    simp only [mem_maximizers_ofUtility, isMaxOn_iff,
      ← feasible_iff_mem_quantities hz hF.2.2.2, Fertility.IsChoice]
    refine and_congr_right fun hn ↦ forall₂_congr fun m hm ↦ ?_
    rw [utility_eq_scale hF.2.2.1 hz hm, utility_eq_scale hF.2.2.1 hz hn,
      mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hz _)]
  ext n
  have hviable : F.c ≤ (z : ℝ) := z.property
  rw [hmem n, mem_solutions_iff hF hz zero_lt_one, and_iff_right hviable, mem_singleton_iff]

/-- At fixed schooling, optimal fertility is weakly increasing over viable incomes.
This is the singleton-maximizer case of Milgrom and Shannon's monotonicity theorem. -/
theorem monotoneOn_quantity {F : Fertility} (hF : F.Regular) :
    MonotoneOn F.quantity (Ici F.c) := by
  have hm : Monotone (fun z : Ici F.c ↦ F.quantity z) := by
    refine monotone_of_maximizers_eq_singleton
      (R := fun _ : Ici F.c ↦ Preference.ofUtility (quantityUtility F))
      (S := fun z ↦ feasibleQuantities F z) (fun _ ↦ quasisupermodular_of_linearOrder _)
      (singleCrossing_const _) ?_ (maximizers_eq_singleton hF)
    intro z₁ z₂ hle
    have hdiv := div_le_div_of_nonneg_left hF.2.2.1.le
      (hF.2.2.1.trans_le z₁.property) (show (z₁ : ℝ) ≤ z₂ from hle)
    exact strongSetLE_Icc le_rfl
      (div_le_div_of_nonneg_right (sub_le_sub_left hdiv 1) hF.2.2.2.le)
  intro z₁ hz₁ z₂ hz₂ hle
  exact hm (a := ⟨z₁, hz₁⟩) (b := ⟨z₂, hz₂⟩) hle

end MathEconLib.Examples.Macroeconomics.GalorWeil.FertilityProgram
