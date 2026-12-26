/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLibExamples
import Mathlib.Tactic.NormNum

/-!
# Fertility tests through the examples umbrella

Check the global choice characterization, both sides of the income cutoff, its
boundary, and a change in the time cost. Children are a divisible quantity.
-/

-- Only private fixtures and anonymous checks belong in this test.
set_option linter.privateModule false

noncomputable section
open MathEconLib.Examples.Macroeconomics.GalorWeil

namespace MathEconLibTest.Macroeconomics.Fertility

example {F : Fertility} {z b n : ℝ} (h : F.Regular) (hz : 0 < z) (hb : 0 < b) :
    F.IsChoice z b n ↔ F.c ≤ z ∧ n = F.quantity z :=
  Fertility.isChoice_iff h hz hb

example (F : Fertility) (h : F.Regular) {z₁ z₂ : ℝ} (hz : F.c < z₁)
    (hlt : z₁ < z₂) (hcut : z₂ ≤ F.c / (1 - F.γ)) :
    F.quantity z₁ < F.quantity z₂ :=
  F.quantity_strict_income h hz hlt hcut

example (F : Fertility) (h : F.Regular) {z k₁ k₂ : ℝ} (hz : F.c < z)
    (hk : 0 < k₁) (hlt : k₁ < k₂) :
    ({ F with k := k₂ } : Fertility).quantity z <
      ({ F with k := k₁ } : Fertility).quantity z :=
  F.quantity_strict_cost h hz hk hlt

/-- Feasibility helpers require no preference-weight assumptions. -/
example {F : Fertility} {z n : ℝ} (hk : 0 ≤ F.k) (hz : 0 < z)
    (hf : F.Feasible z n) : F.c ≤ z :=
  Fertility.feasible_income hk hz hf

example {F : Fertility} {n : ℝ} (hc : 0 < F.c) (hk : 0 < F.k)
    (hf : F.Feasible F.c n) : n = 0 :=
  Fertility.boundary_feasible_zero hc hk hf

-- Negative income shows why the raw budget predicate alone is not time feasibility.
example : (⟨1 / 2, 1, 1⟩ : Fertility).Feasible (-1) 2 ∧ (1 : ℝ) < 2 * 1 := by
  norm_num [Fertility.Feasible]

private def household : Fertility := ⟨3 / 10, 1, 1 / 10⟩

private theorem regular : household.Regular := by norm_num [household, Fertility.Regular]

/- Income can move fertility from zero at the floor to one, two and three.
The result holds for every positive value per child, including at the kink. -/
example {b : ℝ} (hb : 0 < b) (n : ℝ) :
    (¬ household.Feasible (9 / 10) n) ∧
    (household.IsChoice 1 b n ↔ n = 0) ∧
    (household.IsChoice (10 / 9) b n ↔ n = 1) ∧
    (household.IsChoice (5 / 4) b n ↔ n = 2) ∧
    (household.IsChoice (10 / 7) b n ↔ n = 3) := by
  constructor
  · intro hf
    have := Fertility.feasible_income regular.2.2.2.le (by norm_num : (0 : ℝ) < 9 / 10) hf
    norm_num [household] at this
  · rw [Fertility.isChoice_iff regular (by norm_num : (0 : ℝ) < 1) hb,
        Fertility.isChoice_iff regular (by norm_num : (0 : ℝ) < 10 / 9) hb,
        Fertility.isChoice_iff regular (by norm_num : (0 : ℝ) < 5 / 4) hb,
        Fertility.isChoice_iff regular (by norm_num : (0 : ℝ) < 10 / 7) hb]
    norm_num [household, Fertility.quantity, Parent.childTime]

example {b z : ℝ} (hb : 0 < b) (hz : 10 / 7 ≤ z) (n : ℝ) :
    household.IsChoice z b n ↔ n = 3 := by
  have h0 : 0 < z := by linarith
  have hc : household.c ≤ z := by change 1 ≤ z; linarith
  have hcut : household.c / (1 - household.γ) ≤ z := by
    norm_num [household]
    exact hz
  rw [Fertility.isChoice_iff regular h0 hb, and_iff_right hc,
    (household.quantity_saturated_iff regular h0).mpr hcut]
  norm_num [household]

/- Doubling the time cost per child at the same income halves the optimum.
Here the new quantity is fractional because this is a divisible choice. -/
example {b : ℝ} (hb : 0 < b) (n : ℝ) :
    ({household with k := 1 / 5} : Fertility).IsChoice 2 b n ↔ n = 3 / 2 := by
  have hr : ({household with k := 1 / 5} : Fertility).Regular := by
    norm_num [household, Fertility.Regular]
  rw [Fertility.isChoice_iff hr (by norm_num) hb]
  norm_num [household, Fertility.quantity, Parent.childTime]

end MathEconLibTest.Macroeconomics.Fertility

end
