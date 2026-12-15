/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EarthTechnology

/-!
# Clearing a positive residual renewable flow

The positive activity solves the quadratic resource equation exactly. Its
associated shadow price is positive and falls when residual supply rises.
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth

theorem weight_pos (a : ℝ) : 0 < weight a := by
  unfold weight
  positivity

theorem activity_pos {A μ a S : ℝ} (_hA : 0 < A) (_hμ : 0 ≤ μ) (hS : 0 < S) :
    0 < activity A μ a S := by
  have hflow : 0 < 2 * S / weight a := div_pos (by positivity) (weight_pos a)
  have hrad : 0 ≤ (μ * A) ^ 2 + 2 * S / weight a := by positivity
  have hsquare := Real.sq_sqrt hrad
  have hroot := Real.sqrt_nonneg ((μ * A) ^ 2 + 2 * S / weight a)
  unfold activity
  nlinarith

theorem activity_clears {A μ a S : ℝ} (_hA : 0 < A) (_hμ : 0 ≤ μ) (hS : 0 < S) :
    useAt A μ a (activity A μ a S) = S := by
  have hw := weight_pos a
  have hrad : 0 ≤ (μ * A) ^ 2 + 2 * S / weight a := by positivity
  have hsquare := Real.sq_sqrt hrad
  have hcancel : weight a * (2 * S / weight a) = 2 * S :=
    mul_div_cancel₀ _ (ne_of_gt hw)
  unfold useAt activity
  nlinarith [congrArg (fun x : ℝ => weight a * x) hsquare]

theorem rent_pos {A μ a S : ℝ} (hA : 0 < A) (hμ : 0 ≤ μ) (hS : 0 < S) :
    0 < rent A μ a S := by
  unfold rent
  exact div_pos hA (add_pos_of_pos_of_nonneg (activity_pos hA hμ hS)
    (mul_nonneg hμ (le_of_lt hA)))

theorem rent_identity {A μ a S : ℝ} (hA : 0 < A) (hμ : 0 ≤ μ) (hS : 0 < S) :
    rent A μ a S * (activity A μ a S + μ * A) = A := by
  have hden : 0 < activity A μ a S + μ * A :=
    add_pos_of_pos_of_nonneg (activity_pos hA hμ hS) (mul_nonneg hμ (le_of_lt hA))
  exact div_mul_cancel₀ A (ne_of_gt hden)

/-- More residual supply raises both sectors' common activity scale. -/
theorem activity_lt_of_supply_lt {A μ a S₁ S₂ : ℝ} (hS₁ : 0 < S₁)
    (hS : S₁ < S₂) : activity A μ a S₁ < activity A μ a S₂ := by
  have hw := weight_pos a
  have hrad : 0 ≤ (μ * A) ^ 2 + 2 * S₁ / weight a := by positivity
  have hquot : 2 * S₁ / weight a < 2 * S₂ / weight a :=
    div_lt_div_of_pos_right (by linarith) hw
  exact sub_lt_sub_right (Real.sqrt_lt_sqrt hrad (by linarith)) _

/-- The resource shadow price strictly decreases with positive residual supply. -/
theorem rent_lt_of_supply_lt {A μ a S₁ S₂ : ℝ} (hA : 0 < A) (hμ : 0 ≤ μ)
    (hS₁ : 0 < S₁) (hS : S₁ < S₂) : rent A μ a S₂ < rent A μ a S₁ := by
  have hden : 0 < activity A μ a S₁ + μ * A :=
    add_pos_of_pos_of_nonneg (activity_pos hA hμ hS₁) (mul_nonneg hμ (le_of_lt hA))
  have hact : activity A μ a S₁ < activity A μ a S₂ := activity_lt_of_supply_lt hS₁ hS
  exact div_lt_div_of_pos_left hA hden (by linarith)

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth
end
