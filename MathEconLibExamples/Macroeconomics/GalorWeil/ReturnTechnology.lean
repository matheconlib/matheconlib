/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.Primitives
public import MathEconLibExamples.Macroeconomics.GalorWeil.Technology
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Technology for the historical trajectory

Specialize the technology in `Technology` to a unit intercept. When the two
child-time parameters coincide, parents choose zero schooling at growth rates up
to one and strictly positive schooling above one. The proof checks global returns.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828. [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Return

def H (e g : ℝ) := 1 - (1 + g) / ((3 + g) * (1 + e))
def E (g : ℝ) := max 0 ((g - 1) / (g + 3))

theorem hpos {e g : ℝ} (he : 0 ≤ e) (hg : 0 ≤ g) : 0 < H e g := by
  unfold H
  apply sub_pos.mpr
  apply (div_lt_one (by positivity : 0 < (3 + g) * (1 + e))).mpr
  nlinarith

lemma education_corner {g : ℝ} (hg : 0 ≤ g) (hlo : g ≤ 1) : E g = 0 := by
  unfold E
  exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

lemma education_active {g : ℝ} (hg : 1 < g) : 0 < E g := by
  unfold E
  exact lt_of_lt_of_le (div_pos (by linarith : 0 < g - 1) (by linarith)) (le_max_right _ _)

lemma education_bounded {g : ℝ} (hg : 0 ≤ g) : 0 ≤ E g ∧ E g < 1 := by
  refine ⟨le_max_left _ _, ?_⟩
  exact max_lt (by norm_num) ((div_lt_one (by linarith : 0 < g + 3)).mpr (by linarith))

lemma human_capital_choice_high {g : ℝ} (hg : 1 < g) : H (E g) g = 1 / 2 := by
  have he : 0 < (g - 1) / (g + 3) := div_pos (by linarith) (by linarith)
  rw [E, max_eq_right he.le]
  have h1 : 0 < g + 3 := by linarith
  have h2 : 0 < 3 + g := by linarith
  have h3 : 0 < 1 + (g - 1) / (g + 3) := by linarith
  unfold H
  field_simp
  ring

/-- Endogenous education offsets erosion enough to give a uniform capital floor. -/
lemma human_capital_choice_floor {g : ℝ} (hg : 0 ≤ g) : 1 / 2 ≤ H (E g) g := by
  by_cases hlo : g ≤ 1
  · rw [education_corner hg hlo]
    unfold H
    simp only [add_zero, mul_one]
    have hfrac : (1 + g) / (3 + g) ≤ 1 / 2 :=
      (div_le_iff₀ (by linarith : 0 < 3 + g)).mpr (by linarith)
    linarith
  · rw [human_capital_choice_high (lt_of_not_ge hlo)]

end MathEconLibExamples.Macroeconomics.GalorWeil.Return
end
