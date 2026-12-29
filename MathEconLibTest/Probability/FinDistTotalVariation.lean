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

Tests cover the expectation bounds, compatibility with the Bellman distance, and total variation
under coarsening. Two distinct point masses attain the unit-interval bound.
-/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.DynamicProgramming BigOperators

variable {α : Type*} [Fintype α]

example (p q : FinDist α) : StochasticBellman.tv p q = p.tv q := rfl

example (p q : FinDist α) : StochasticBellman.tv p q = (∑ x, |p.pmf x - q.pmf x|) / 2 := rfl

example (p q : FinDist α) : p.tv q = q.tv p := p.tv_comm q

example {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    (p : FinDist α) (f : α → β) (g : β → γ) : (p.map f).map g = p.map (g ∘ f) :=
  p.map_map f g

example {β : Type*} [Fintype β] [DecidableEq β] (p q : FinDist α) (f : α → β) :
    (p.map f).tv (q.map f) ≤ p.tv q :=
  p.tv_map_le q f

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

/-- Merging the two states strictly reduces total variation. -/
example :
    ((FinDist.pure (0 : Fin 2)).map (fun _ ↦ ())).tv
        ((FinDist.pure (1 : Fin 2)).map (fun _ ↦ ())) <
      (FinDist.pure (0 : Fin 2)).tv (FinDist.pure 1) := by
  rw [tv_pure_zero_one]
  norm_num [FinDist.map_eq_finMixture, FinDist.tv]

/-- The indicator of state zero attains the total variation bound for these point masses. -/
example :
    let f : Fin 2 → ℝ := fun x ↦ if x = 0 then 1 else 0
    |(FinDist.pure 0).expect f - (FinDist.pure 1).expect f| =
      (FinDist.pure (0 : Fin 2)).tv (FinDist.pure 1) := by
  dsimp only
  rw [FinDist.expect_pure, FinDist.expect_pure, tv_pure_zero_one]
  norm_num
