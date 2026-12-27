/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.QuantalPricing.ExampleUnique
public import MathEconLibExamples.Econometrics.QuantalPricing.Logistic
import Mathlib.Tactic

/-!
# Symmetry and expected prices in the two-price duopoly

The increasing common response forces every equilibrium to be symmetric at
positive noise. Thus expected price gaps vanish even when low noise admits
multiple equilibrium price levels.
-/

@[expose] public section
noncomputable section

namespace MathEconLib.Examples.Econometrics.QuantalPricing.Duopoly

/-- Write the binary response as the logistic function of its profit difference. -/
theorem highResponse_eq_logistic (τ x : ℝ) :
    highResponse τ x = 1 / (1 + Real.exp ((lowProfit x - highProfit x) / τ)) := by
  have he : Real.exp ((lowProfit x - highProfit x) / τ) *
      Real.exp (highProfit x / τ) = Real.exp (lowProfit x / τ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold highResponse
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  nlinarith

/-- Positive noise preserves the increasing payoff difference in this game. -/
theorem highResponse_monotone {τ : ℝ} (hτ : 0 < τ) : Monotone (highResponse τ) := by
  intro x y hxy
  rw [highResponse_eq_logistic, highResponse_eq_logistic]
  apply one_div_le_one_div_of_le (by positivity)
  apply add_le_add le_rfl
  apply Real.exp_le_exp.mpr
  apply (div_le_div_iff_of_pos_right hτ).mpr
  have hx := profit_difference x
  have hy := profit_difference y
  nlinarith

/-- Every two-player equilibrium is symmetric, including at low noise. -/
theorem qre_pair_symmetric {τ x y : ℝ} (hτ : 0 < τ) (h : IsQREPair τ x y) :
    x = y :=
  monotone_cross_response_symmetric (highResponse_monotone hτ) h.2.2.1 h.2.2.2

/-- Each player's expected price is three plus its probability of the high action. -/
theorem expected_actionPrice (x : ℝ) :
    (1 - x) * (actionPrice false : ℝ) + x * (actionPrice true : ℝ) = 3 + x := by
  norm_num [actionPrice]
  ring

/-- The expected price gap is invariant over the whole equilibrium set. -/
theorem qre_pair_expected_gap_zero {τ x y : ℝ} (hτ : 0 < τ)
    (h : IsQREPair τ x y) : (3 + x) - (3 + y) = 0 := by
  rw [qre_pair_symmetric hτ h, sub_self]

/-- Low noise admits distinct equilibrium expected price levels. -/
theorem low_noise_expected_level_varies : ∃ x y : ℝ,
    IsQREPair (1 / 100) x x ∧ IsQREPair (1 / 100) y y ∧ 3 + x < 3 + y := by
  obtain ⟨x, y, z, hxy, _, hx, hy, _⟩ := three_low_noise_pairs
  exact ⟨x, y, hx, hy, by linarith⟩

/-- Multiplicity changes the expected level, while every equilibrium has zero gap. -/
theorem low_noise_level_varies_gap_invariant :
    (∃ x y : ℝ, IsQREPair (1 / 100) x x ∧ IsQREPair (1 / 100) y y ∧
      3 + x < 3 + y) ∧
    (∀ x y : ℝ, IsQREPair (1 / 100) x y → (3 + x) - (3 + y) = 0) := by
  exact ⟨low_noise_expected_level_varies,
    fun _ _ h ↦ qre_pair_expected_gap_zero (by norm_num) h⟩

end MathEconLib.Examples.Econometrics.QuantalPricing.Duopoly
