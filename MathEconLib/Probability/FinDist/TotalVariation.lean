/-
Copyright (c) 2026 Sven Benson, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson, Bo Cowgill
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Total variation of finite distributions

Total variation is half the sum of the absolute differences between two probability mass functions.
A change in distribution changes the expectation of a real payoff by at most the total variation
times the payoff's span. For payoffs in `[0, 1]`, the bound is total variation itself.

## Main statements

* `FinDist.expect_sub_le_tv_mul_of_span_le`: A one-sided expectation bound from a bound on the
  payoff's span.
* `FinDist.abs_expect_sub_le_tv_mul_of_span_le`: The absolute expectation bound from a bound on
  the payoff's span.
* `FinDist.abs_expect_sub_le_tv`: The absolute expectation bound for payoffs in `[0, 1]`.

## Tags

probability, finite distributions, total variation, expectation
-/

@[expose] public section

open BigOperators

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α]

/-- Total variation distance, half the L1 distance between the probability mass functions. -/
noncomputable def tv (p q : FinDist α) : ℝ := (∑ x, |p.pmf x - q.pmf x|) / 2

/-- Total variation is symmetric. -/
theorem tv_comm (p q : FinDist α) : p.tv q = q.tv p := by
  unfold tv
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ abs_sub_comm _ _

/-- The difference in expected payoff is bounded above by total variation times any upper bound on
the span of the payoff. -/
theorem expect_sub_le_tv_mul_of_span_le (p q : FinDist α) (f : α → ℝ) {d : ℝ}
    (h : ∀ x y, f x - f y ≤ d) : p.expect f - q.expect f ≤ p.tv q * d := by
  obtain ⟨z, _⟩ := p.exists_pmf_pos
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ f ⟨z, Finset.mem_univ _⟩
  let c := f i + d / 2
  let g := fun x ↦ f x - c
  have shift (D : FinDist α) : D.expect g = D.expect f - c := by
    change D.expect (fun x ↦ f x - (fun _ : α ↦ c) x) = _
    rw [D.expect_sub, D.expect_const]
  rw [show p.expect f - q.expect f = p.expect g - q.expect g by
    rw [shift, shift]
    ring]
  unfold tv
  rw [show (∑ x, |p.pmf x - q.pmf x|) / 2 * d =
      (∑ x, |p.pmf x - q.pmf x|) * (d / 2) by ring]
  simp only [expect_eq_sum, smul_eq_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  have hx : |g x| ≤ d / 2 := by
    dsimp only [g, c]
    exact abs_le.mpr ⟨by linarith [hi x (Finset.mem_univ _)], by linarith [h x i]⟩
  rw [← sub_mul]
  calc
    _ ≤ |(p.pmf x - q.pmf x) * g x| := le_abs_self _
    _ ≤ _ := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

/-- The absolute expectation difference is bounded by total variation times any upper bound on
the payoff's span. -/
theorem abs_expect_sub_le_tv_mul_of_span_le (p q : FinDist α) (f : α → ℝ) {d : ℝ}
    (h : ∀ x y, f x - f y ≤ d) : |p.expect f - q.expect f| ≤ p.tv q * d := by
  have hpq := p.expect_sub_le_tv_mul_of_span_le q f h
  have hqp := q.expect_sub_le_tv_mul_of_span_le p f h
  rw [tv_comm q p] at hqp
  exact abs_le.mpr ⟨by simpa only [neg_sub] using neg_le_neg hqp, hpq⟩

/-- For a payoff taking values in `[0, 1]`, the absolute expectation difference is bounded by total
variation. -/
theorem abs_expect_sub_le_tv (p q : FinDist α) (f : α → ℝ)
    (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, f x ≤ 1) : |p.expect f - q.expect f| ≤ p.tv q := by
  have span : ∀ x y, f x - f y ≤ 1 := fun x y ↦ (sub_le_self _ (h₀ y)).trans (h₁ x)
  simpa only [mul_one] using p.abs_expect_sub_le_tv_mul_of_span_le q f span

end MathEconLib.Probability.FinDist
