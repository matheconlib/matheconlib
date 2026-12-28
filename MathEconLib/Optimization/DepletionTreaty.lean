/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Balanced transfers against cross-border depletion

A country earns C under cooperation, D in a one-time deviation and F in the subsequent
permanent fallback. A signed annual transfer is paid only for compliance. With a common
discount factor b in [0,1), normalized deviation value is (1-b)D + bF. Transfers are
unrestricted across countries and must balance each year. Fallback credibility and
monitoring are outside this first-deviation test.

Write T = D − C for the temptation and G = C − F for the gain over fallback.
The aggregate test needs no country-by-country sign restrictions.
-/

public section

namespace MathEconLib.Optimization.DepletionTreaty

variable {ι : Type*} [Fintype ι]

/-- The smallest transfer covering a country's normalized deviation payoff. -/
theorem deterrence_iff (C D F b t : ℝ) :
    (1 - b) * D + b * F ≤ C + t ↔ (1 - b) * (D - C) - b * (C - F) ≤ t := by
  constructor <;> intro h <;> linarith

/-- A balanced schedule covers all reservation transfers iff their sum is nonpositive.
Give any surplus to the designated residual recipient. -/
theorem balanced_iff (j : ι) (need : ι → ℝ) :
    (∃ t : ι → ℝ, (∑ i, t i) = 0 ∧ ∀ i, need i ≤ t i) ↔ (∑ i, need i) ≤ 0 := by
  classical
  constructor
  · rintro ⟨t, ht, h⟩
    exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i)).trans ht.le
  · intro h
    refine ⟨fun i ↦ need i + if i = j then -(∑ k, need k) else 0, ?_, ?_⟩
    · simp [Finset.sum_add_distrib]
    · intro i
      apply le_add_of_nonneg_right
      split
      · exact neg_nonneg.mpr h
      · exact le_rfl

/-- With transferable payoffs, aggregate discounted gains must cover aggregate
short-run temptations. This condition also constructs a balanced allocation. -/
theorem treaty_iff (j : ι) (C D F : ι → ℝ) (b : ℝ) :
    (∃ t : ι → ℝ, (∑ i, t i) = 0 ∧ ∀ i,
      (1 - b) * D i + b * F i ≤ C i + t i) ↔
      (1 - b) * (∑ i, (D i - C i)) ≤ b * (∑ i, (C i - F i)) := by
  simp only [deterrence_iff]
  rw [balanced_iff j (fun i ↦ (1 - b) * (D i - C i) - b * (C i - F i))]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sub_nonpos]

/-- Exact patience threshold when the aggregate difference between deviation and
fallback is positive. Intersect this condition with the economic domain 0 ≤ b < 1. -/
theorem patience_iff (j : ι) (C D F : ι → ℝ) (b : ℝ)
    (hp : 0 < (∑ i, (D i - C i)) + ∑ i, (C i - F i)) :
    (∃ t : ι → ℝ, (∑ i, t i) = 0 ∧ ∀ i,
      (1 - b) * D i + b * F i ≤ C i + t i) ↔
      (∑ i, (D i - C i)) / ((∑ i, (D i - C i)) + ∑ i, (C i - F i)) ≤ b := by
  rw [treaty_iff j, div_le_iff₀ hp, mul_add, sub_mul, one_mul]
  constructor <;> intro h <;> linarith

end MathEconLib.Optimization.DepletionTreaty
