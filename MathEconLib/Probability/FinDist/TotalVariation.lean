/-
Copyright (c) 2026 Sven Benson, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson, Bo Cowgill
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Order.Interval.Set.Basic
import MathEconLib.ForMathlib.Analysis.Convex.DotProduct
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Total variation of finite distributions

Total variation is half the sum of the absolute differences between two probability mass functions.
A change in distribution changes the expectation of a real payoff by at most the total variation
times the payoff's span. For payoffs in `[0, 1]`, the bound is total variation itself.

## Main statements

* `FinDist.image_expect_sub_Icc`: The exact interval of expectation differences when the payoff
  ranges over a fixed interval at every outcome.
* `FinDist.expect_sub_le_tv_mul_of_span_le`: A one-sided expectation bound from a bound on the
  payoff's span.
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

/-- When each payoff lies in the same interval, the expectation differences fill the
symmetric interval with radius equal to total variation times the payoff interval's width. -/
theorem image_expect_sub_Icc (p q : FinDist α) (l u : ℝ) (h : l ≤ u) :
    (fun f : α → ℝ ↦ p.expect f - q.expect f) '' Set.Icc (fun _ ↦ l) (fun _ ↦ u) =
      Set.Icc (-(p.tv q * (u - l))) (p.tv q * (u - l)) := by
  let w := fun i ↦ p.pmf i - q.pmf i
  let r : α → ℝ := fun _ ↦ (u - l) / 2
  let m : α → ℝ := fun _ ↦ l + (u - l) / 2
  have hr : 0 ≤ r := fun _ ↦ div_nonneg (sub_nonneg.mpr h) zero_le_two
  have hbox : Set.Icc (fun _ : α ↦ l) (fun _ ↦ u) = (fun f ↦ m + f) '' Set.Icc (-r) r := by
    rw [Set.image_const_add_Icc]
    congr 1 <;> ext i <;> simp [m, r, add_assoc]
  have hid : (fun f : α → ℝ ↦ p.expect f - q.expect f) ∘ (fun f ↦ m + f) =
      (fun f ↦ w ⬝ᵥ f) := by
    ext f
    simp only [Function.comp_apply, m, expect_add, expect_const, add_sub_add_left_eq_sub]
    simp only [expect_eq_sum, dotProduct, w, sub_mul, smul_eq_mul, Finset.sum_sub_distrib]
  have hrange : ∑ i, |w i| * r i = p.tv q * (u - l) := by
    simp only [w, r, tv, ← Finset.sum_mul]
    ring
  rw [hbox, ← Set.image_comp, hid, image_dotProduct_Icc w r hr, hrange]

/-- The difference in expected payoff is bounded above by total variation times any upper bound on
the span of the payoff. -/
theorem expect_sub_le_tv_mul_of_span_le (p q : FinDist α) (f : α → ℝ) {d : ℝ}
    (h : ∀ x y, f x - f y ≤ d) : p.expect f - q.expect f ≤ p.tv q * d := by
  obtain ⟨z, _⟩ := p.exists_pmf_pos
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ f ⟨z, Finset.mem_univ _⟩
  have hd : 0 ≤ d := by simpa using h i i
  have hf : f ∈ Set.Icc (fun _ ↦ f i) (fun _ ↦ f i + d) :=
    ⟨fun x ↦ hi x (Finset.mem_univ _), fun x ↦ by linarith [h x i]⟩
  have hm := Set.mem_image_of_mem (fun g : α → ℝ ↦ p.expect g - q.expect g) hf
  rw [image_expect_sub_Icc p q _ _ (le_add_of_nonneg_right hd), add_sub_cancel_left] at hm
  exact hm.2

/-- For a payoff taking values in `[0, 1]`, the absolute expectation difference is bounded by total
variation. -/
theorem abs_expect_sub_le_tv (p q : FinDist α) (f : α → ℝ)
    (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, f x ≤ 1) : |p.expect f - q.expect f| ≤ p.tv q := by
  have hf : f ∈ Set.Icc (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) := ⟨h₀, h₁⟩
  have hm := Set.mem_image_of_mem (fun g : α → ℝ ↦ p.expect g - q.expect g) hf
  rw [image_expect_sub_Icc p q _ _ zero_le_one, sub_zero, mul_one] at hm
  exact abs_le.mpr hm

end MathEconLib.Probability.FinDist
