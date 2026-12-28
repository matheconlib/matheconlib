/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib.Optimization.Scarcity

/-!
# A price exists below the minimum but can fail at the minimum

On the unit interval, supply is 1 − x², target is 1, and cost is 1 − x.
Only zero is feasible. Every finite price gives a penalized cost below one
somewhere. At any smaller budget a sufficiently large price works uniformly.
-/

namespace MathEconLibTest.Scarcity

example {x : ℝ} (h : 1 ≤ 1 - x ^ 2) : 1 - x = 1 := by
  have : x ^ 2 = 0 := by nlinarith [sq_nonneg x]
  simp [sq_eq_zero_iff.mp this]

example (p : ℝ) (hp : 0 ≤ p) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, 1 - x + p * x ^ 2 < 1 := by
  let x := (p + 1)⁻¹
  have h : 0 < p + 1 := by linarith
  have hx : 0 < x := inv_pos.mpr h
  have he : (p + 1) * x = 1 := mul_inv_cancel₀ h.ne'
  refine ⟨x, ⟨hx.le, ?_⟩, ?_⟩
  · nlinarith [mul_nonneg hp hx.le]
  · have hl : p * x < 1 := by linarith
    nlinarith [mul_lt_mul_of_pos_right hl hx]

example (B : ℝ) (hb : B < 1) :
    ∃ p : ℝ, 0 ≤ p ∧ ∀ x : ℝ, B < 1 - x + p * x ^ 2 := by
  have hd : 0 < 1 - B := by linarith
  refine ⟨(1 - B)⁻¹, (inv_pos.mpr hd).le, fun x ↦ ?_⟩
  apply (mul_lt_mul_iff_right₀ hd).mp
  rw [mul_add, ← mul_assoc (1 - B) _ (x ^ 2), mul_inv_cancel₀ hd.ne', one_mul]
  nlinarith [sq_nonneg (2 * x - (1 - B)), sq_pos_of_pos hd]

end MathEconLibTest.Scarcity
