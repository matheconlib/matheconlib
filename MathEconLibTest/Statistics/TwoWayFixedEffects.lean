/-
Copyright (c) 2027 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

import MathEconLib.Statistics.TwoWayFixedEffects
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The two-way fixed effects regression: unequal masses, a missing cell, and a lost rank

In the first example the panel is unbalanced and the coefficient puts a negative weight on a treated
cell. In the second the treatment is a group effect, and every number is a least-squares
coefficient.
-/

set_option linter.privateModule false

open MathEconLib.Statistics MathEconLib.Statistics.TwoWayFixedEffects
open MathEconLib.Statistics.LinearRegression

namespace TwoWayFixedEffectsTest

/-- Cell masses. The second group is not observed at the first date, and masses are unequal. -/
def mass : Fin 2 → Fin 3 → ℝ
  | 0, 0 => 5
  | 0, 1 => 1
  | 0, 2 => 2
  | 1, 0 => 0
  | 1, 1 => 2
  | 1, 2 => 1

/-- The first group is treated from the second date, and the second group at the third. -/
def treated : Fin 2 → Fin 3 → ℝ
  | 0, 0 => 0
  | 0, 1 => 1
  | 0, 2 => 1
  | 1, 0 => 0
  | 1, 1 => 0
  | 1, 2 => 1

theorem mass_nonneg (g : Fin 2) (t : Fin 3) : 0 ≤ mass g t := by
  fin_cases g <;> fin_cases t <;> norm_num [mass]

/-- With these masses, the least-squares coefficient is `τ₀₁ - τ₀₂ + τ₁₂`. The later effect in the
early group has weight `-1`, so the coefficient can be negative when all effects are positive. -/
theorem coeff_eq {y τ : Fin 2 → Fin 3 → ℝ} {a : (Fin 2 → ℝ) × (Fin 3 → ℝ)} {β : ℝ}
    (fit : IsLeastSquaresCoeff
      ((controls mass).coprod (LinearMap.toSpanSingleton ℝ _ (cells mass treated)))
      (cells mass y) (a, β))
    {p : Fin 2 → ℝ} {q : Fin 3 → ℝ}
    (trend : ∀ g t, mass g t ≠ 0 → y g t = p g + q t + treated g t * τ g t) :
    β = τ 0 1 - τ 0 2 + τ 1 2 := by
  obtain ⟨u, v, h⟩ := exists_isTwoWayContrast mass_nonneg treated
  have key := coeff_mul_eq mass_nonneg fit (fun _ _ ↦ rfl) h trend
  have hg0 := h.sum_date 0
  have hg1 := h.sum_date 1
  have ht0 := h.sum_group 0
  have ht1 := h.sum_group 1
  have ht2 := h.sum_group 2
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, mass, treated] at key hg0 hg1 ht0 ht1 ht2
  have e1 : u 0 + v 0 = 0 := by linarith
  have e2 : 1 - (u 0 + v 1) = 1 / 3 := by linarith
  have e3 : 1 - (u 0 + v 2) = -1 / 6 := by linarith
  have e4 : 0 - (u 1 + v 1) = -1 / 6 := by linarith
  have e5 : 1 - (u 1 + v 2) = 1 / 3 := by linarith
  rw [e1, e2, e3, e4, e5] at key
  linarith

/-- If one group is always treated and the other never, the treatment is a group effect, and every
number is a least-squares coefficient. The identity then reads `0 = 0`. -/
example {n : Bool → Bool → ℝ} (y : Bool → Bool → ℝ) (β : ℝ) :
    ∃ a, IsLeastSquaresCoeff ((controls n).coprod (LinearMap.toSpanSingleton ℝ _
      (cells n fun g _ ↦ if g then 1 else 0))) (cells n y) (a, β) := by
  have hc : LinearMap.toSpanSingleton ℝ _ (cells n fun g _ ↦ if g then (1 : ℝ) else 0) =
      (controls n).comp (LinearMap.toSpanSingleton ℝ _
        ((fun g ↦ if g then (1 : ℝ) else 0), (0 : Bool → ℝ))) := by
    ext1
    simp [controls_apply]
  obtain ⟨a, ha⟩ := exists_isLeastSquaresCoeff (controls n) (cells n y)
  refine ⟨a - β • ((fun g ↦ if g then (1 : ℝ) else 0), (0 : Bool → ℝ)), ?_⟩
  have hr : ((controls n).coprod ((controls n).comp (LinearMap.toSpanSingleton ℝ _
      ((fun g ↦ if g then (1 : ℝ) else 0), (0 : Bool → ℝ))))).range = (controls n).range := by
    rw [LinearMap.range_coprod, sup_eq_left]
    exact LinearMap.range_comp_le_range _ _
  rw [hc, IsLeastSquaresCoeff, hr, LinearMap.coprod_apply, LinearMap.comp_apply,
    LinearMap.toSpanSingleton_apply, ← map_add, sub_add_cancel]
  exact ha

/-- A real regressor with one slope, between any two kinds of labels, such as log distance between
exporters and importers. If some variation is left after removing both effects, every
least-squares coefficient is the slope. -/
example {X M : Type*} [Fintype X] [Fintype M] {n y D D' : X → M → ℝ} (hn : ∀ i j, 0 ≤ n i j)
    {a : (X → ℝ) × (M → ℝ)} {β b : ℝ}
    (fit : IsLeastSquaresCoeff ((controls n).coprod (LinearMap.toSpanSingleton ℝ _ (cells n D)))
      (cells n y) (a, β))
    {u p : X → ℝ} {v q : M → ℝ} (residual : ∀ i j, D' i j = D i j - (u i + v j))
    (contrast : IsTwoWayContrast fun i j ↦ n i j * D' i j)
    (variation : ∑ i, ∑ j, n i j * D' i j ^ 2 ≠ 0)
    (model : ∀ i j, n i j ≠ 0 → y i j = p i + q j + b * D i j) : β = b := by
  have h := coeff_mul_eq hn fit residual contrast model
  refine mul_right_cancel₀ variation (h.trans ?_)
  rw [sum_sq_eq residual contrast, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end TwoWayFixedEffectsTest
