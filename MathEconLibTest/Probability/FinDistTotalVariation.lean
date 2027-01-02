/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib
import Mathlib.Tactic.NormNum

/-!
# Finite total variation through the public import

Tests cover the expectation bounds, compatibility with the Bellman distance, and equality in the
expectation bounds for disjoint and overlapping laws.
-/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.DynamicProgramming BigOperators

variable {α : Type*} [Fintype α]

example (p q : FinDist α) : StochasticBellman.tv p q = p.tv q := rfl

example (p q : FinDist α) : StochasticBellman.tv p q = (∑ x, |p.pmf x - q.pmf x|) / 2 := rfl

example (p q : FinDist α) : p.tv q = q.tv p := p.tv_comm q

example (p q : FinDist α) (f : α → ℝ) {d : ℝ} (h : ∀ x y, f x - f y ≤ d) :
    p.expect f - q.expect f ≤ p.tv q * d :=
  p.expect_sub_le_tv_mul_of_span_le q f h

example (p q : FinDist α) (f : α → ℝ) (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, f x ≤ 1) :
    |p.expect f - q.expect f| ≤ p.tv q :=
  p.abs_expect_sub_le_tv q f h₀ h₁

example (a : Fin 2) : (FinDist.pure a).tv (FinDist.pure a) = 0 := by
  simp [FinDist.tv]

private theorem tv_pure_zero_one : (FinDist.pure (0 : Fin 2)).tv (FinDist.pure 1) = 1 := by
  rw [FinDist.tv, Fin.sum_univ_two, FinDist.pure_pmf_self, FinDist.pure_pmf_self,
    FinDist.pure_pmf_of_ne (by decide : (1 : Fin 2) ≠ 0),
    FinDist.pure_pmf_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  norm_num

/-- The indicator of state zero attains the total variation bound for these point masses. -/
example :
    let f : Fin 2 → ℝ := fun x ↦ if x = 0 then 1 else 0
    |(FinDist.pure 0).expect f - (FinDist.pure 1).expect f| =
      (FinDist.pure (0 : Fin 2)).tv (FinDist.pure 1) := by
  dsimp only
  rw [FinDist.expect_pure, FinDist.expect_pure, tv_pure_zero_one]
  norm_num

/-- A payoff with values `3` and `1` attains the span bound for overlapping laws. -/
example :
    let p := FinDist.pure (0 : Fin 2)
    let q := FinDist.mixture ⟨1 / 2, by constructor <;> norm_num⟩ p (FinDist.pure 1)
    let f : Fin 2 → ℝ := fun x ↦ if x = 0 then 3 else 1
    p.tv q = 1 / 2 ∧ p.expect f - q.expect f = 1 ∧ p.expect f - q.expect f = p.tv q * 2 := by
  intro p q f
  have htv : p.tv q = 1 / 2 := by
    simp only [p, q, FinDist.tv, Fin.sum_univ_two, FinDist.mixture_pmf, FinDist.pure_pmf]
    norm_num
  have hdiff : p.expect f - q.expect f = 1 := by
    simp only [p, q, f, FinDist.expect_mixture, FinDist.expect_pure, smul_eq_mul]
    norm_num
  refine ⟨htv, hdiff, le_antisymm (p.expect_sub_le_tv_mul_of_span_le q f ?_) ?_⟩
  · intro x y
    dsimp only [f]
    split <;> split <;> norm_num
  · rw [htv, hdiff]
    norm_num
