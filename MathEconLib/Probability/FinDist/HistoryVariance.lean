/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.Probability.FinDist.History
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-! # Second moments of centered increments along a finite history -/

@[expose] public section

namespace MathEconLib.Probability.FinDist

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem expect_inner (d : FinDist A) (f : A → E) (x : E) :
    inner ℝ x (d.expect f) = d.expect (fun a ↦ inner ℝ x (f a)) := by
  simp only [expect_eq_sum, inner_sum, real_inner_smul_right, smul_eq_mul]

-- Orthogonality to a fixed vector at this history removes the cross term.
private theorem expect_norm_add_sq (d : FinDist A) (f : A → E) (x : E)
    (h : d.expect f = 0) :
    d.expect (fun a ↦ ‖x + f a‖ ^ 2) = ‖x‖ ^ 2 + d.expect (fun a ↦ ‖f a‖ ^ 2) := by
  simp_rw [norm_add_sq_real]
  rw [show (fun a ↦ ‖x‖ ^ 2 + 2 * inner ℝ x (f a) + ‖f a‖ ^ 2) =
      (fun a ↦ ‖x‖ ^ 2 + 2 * inner ℝ x (f a)) + (fun a ↦ ‖f a‖ ^ 2) from rfl,
    expect_add, expect_const_add]
  have hm : d.expect (fun a ↦ 2 * inner ℝ x (f a)) = 0 := by
    have hs := expect_smul d (2 : ℝ) (fun a ↦ inner ℝ x (f a))
    rw [← expect_inner, h, inner_zero_right, smul_zero] at hs
    exact hs
  rw [hm, add_zero]

/-- Centering a finite law subtracts the squared distance of its mean from the reference
point from its second moment about that point. -/
theorem expect_norm_sub_expect_sq (d : FinDist A) (f : A → E) (z : E) :
    d.expect (fun a ↦ ‖f a - d.expect f‖ ^ 2) =
      d.expect (fun a ↦ ‖f a - z‖ ^ 2) - ‖d.expect f - z‖ ^ 2 := by
  have h : d.expect (fun a ↦ f a - d.expect f) = 0 := by
    rw [expect_sub d f (fun _ ↦ d.expect f), expect_const, sub_self]
  have he := expect_norm_add_sq d (fun a ↦ f a - d.expect f) (d.expect f - z) h
  have heq (a : A) : d.expect f - z + (f a - d.expect f) = f a - z := by abel
  simp only [heq] at he
  linarith

namespace History

/-- The sum of the first `T` increments of a centered history process has second
moment at most `T * C` when each conditional second moment is bounded by `C`.
At each step the conditional mean makes the increment orthogonal in expectation
to the accumulated past. -/
theorem expect_norm_cumulative_sq_le (k : Kernel A) (f : ∀ n, History A n → A → E)
    {C : ℝ} (hmean : ∀ n h, (k n h).expect (f n h) = 0)
    (hvar : ∀ n h, (k n h).expect (fun a ↦ ‖f n h a‖ ^ 2) ≤ C) (T : ℕ) :
    (law k T).expect (fun h ↦ ‖cumulative f T h‖ ^ 2) ≤ (T : ℝ) * C := by
  induction T with
  | zero => simp [cumulative, expect_const]
  | succ n ih =>
    rw [expect_law_succ]
    simp only [cumulative, expect_norm_add_sq _ _ _ (hmean _ _)]
    calc
      _ ≤ (law k n).expect (fun h ↦ ‖cumulative f n h‖ ^ 2 + C) :=
        expect_mono _ _ _ fun h ↦ add_le_add_right (hvar n h) _
      _ = (law k n).expect (fun h ↦ ‖cumulative f n h‖ ^ 2) + C := by
        have he := expect_add (law k n) (fun h ↦ ‖cumulative f n h‖ ^ 2) (fun _ ↦ C)
        rw [expect_const] at he
        exact he
      _ ≤ ((n + 1 : ℕ) : ℝ) * C := by push_cast; linarith

end History
end MathEconLib.Probability.FinDist
