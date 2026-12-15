/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.Primitives
import Mathlib.Tactic.Linarith

/-!
# Inverting potential income

At positive human capital, equation (11) can be inverted for effective land per adult.
The result allows a test of the income frontier using only parental choices.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828. [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil

/-- Resource level that produces potential income y, holding current education
and the current rate of technological progress fixed. -/
def incomeResources (P : Model) (s : State) (y : ℝ) : ℝ :=
  (y / (P.h s.e s.g) ^ P.α) ^ (1 / (1 - P.α))

lemma capital_factor_pos {P : Model} {s : State} (hr : P.Regular)
    (he : 0 ≤ s.e) (hg : 0 ≤ s.g) : 0 < (P.h s.e s.g) ^ P.α :=
  Real.rpow_pos_of_pos (hr.2.2.2.2.2.2.2.1 _ _ he hg) _

lemma incomeResources_pos {P : Model} {s : State} {y : ℝ} (hr : P.Regular)
    (he : 0 ≤ s.e) (hg : 0 ≤ s.g) (hy : 0 < y) : 0 < incomeResources P s y :=
  Real.rpow_pos_of_pos (div_pos hy (capital_factor_pos hr he hg)) _

/-- Exact inversion of the original production/wage equation (11). -/
theorem incomeResources_income {P : Model} {s : State} {y : ℝ} (hr : P.Regular)
    (he : 0 ≤ s.e) (hg : 0 ≤ s.g) (hy : 0 < y) :
    z P {s with x := incomeResources P s y} = y := by
  have hH := capital_factor_pos hr he hg
  have hp : 1 - P.α ≠ 0 := by have := hr.2.1; linarith
  simp only [z, incomeResources, one_div]
  rw [Real.rpow_inv_rpow (div_pos hy hH).le hp]
  exact mul_div_cancel₀ _ hH.ne'

lemma resources_lt_iff_income_lt {P : Model} {s : State} {y : ℝ} (hr : P.Regular)
    (he : 0 ≤ s.e) (hg : 0 ≤ s.g) (hx : 0 < s.x) (hy : 0 < y) :
    incomeResources P s y < s.x ↔ y < z P s := by
  have hH := capital_factor_pos hr he hg
  have hp : 0 < 1 - P.α := by have := hr.2.1; linarith
  rw [incomeResources, one_div, Real.rpow_inv_lt_iff_of_pos (div_pos hy hH).le hx.le hp]
  rw [div_lt_iff₀ hH]
  simp only [z, mul_comm]

end MathEconLibExamples.Macroeconomics.GalorWeil
end
