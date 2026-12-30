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

/-- The second moment of the cumulative sum is exactly the sum of the
expected conditional second moments. Centering is required at positive-mass
prefixes only. -/
theorem expect_norm_cumulative_sq_eq_sum (k : Kernel A) (f : ∀ n, History A n → A → E)
    (hmean : ∀ n h, h ∈ (law k n).support → (k n h).expect (f n h) = 0) (T : ℕ) :
    (law k T).expect (fun h ↦ ‖cumulative f T h‖ ^ 2) =
      ∑ t ∈ Finset.range T, (law k t).expect (fun h ↦ (k t h).expect (fun a ↦ ‖f t h a‖ ^ 2)) := by
  induction T with
  | zero => simp [cumulative, expect_const]
  | succ n ih =>
    rw [expect_law_succ, Finset.sum_range_succ, ← ih, ← expect_add]
    rw [expect_eq_sum_support (law k n), expect_eq_sum_support (law k n)]
    apply Finset.sum_congr rfl
    intro h hh
    rw [Pi.add_apply]
    exact congrArg (fun x : ℝ ↦ (law k n).pmf h • x)
      (expect_norm_add_sq (k n h) (f n h) (cumulative f n h) (hmean n h hh))

/-- A variance budget can depend on the time and the observed prefix. Only
the budgets on positive-mass prefixes before the horizon are used. -/
theorem expect_norm_cumulative_sq_le_budget (k : Kernel A)
    (f : ∀ n, History A n → A → E)
    (hmean : ∀ n h, h ∈ (law k n).support → (k n h).expect (f n h) = 0)
    (T : ℕ) (budget : ∀ n, History A n → ℝ)
    (hvar : ∀ n < T, ∀ h ∈ (law k n).support,
      (k n h).expect (fun a ↦ ‖f n h a‖ ^ 2) ≤ budget n h) :
    (law k T).expect (fun h ↦ ‖cumulative f T h‖ ^ 2) ≤
      ∑ t ∈ Finset.range T, (law k t).expect (budget t) := by
  rw [expect_norm_cumulative_sq_eq_sum k f hmean]
  exact Finset.sum_le_sum fun t ht ↦
    expect_mono_of_support _ _ _ (hvar t (Finset.mem_range.mp ht))

/-- The sum of the first `T` increments of a centered history process has second
moment at most `T * C` when each conditional second moment is bounded by `C`. -/
theorem expect_norm_cumulative_sq_le (k : Kernel A) (f : ∀ n, History A n → A → E)
    {C : ℝ} (hmean : ∀ n h, (k n h).expect (f n h) = 0)
    (hvar : ∀ n h, (k n h).expect (fun a ↦ ‖f n h a‖ ^ 2) ≤ C) (T : ℕ) :
    (law k T).expect (fun h ↦ ‖cumulative f T h‖ ^ 2) ≤ (T : ℝ) * C := by
  simpa only [expect_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
    expect_norm_cumulative_sq_le_budget k f (fun n h _ ↦ hmean n h) T
      (fun _ _ ↦ C) (fun n _ h _ ↦ hvar n h)

end History
end MathEconLib.Probability.FinDist
