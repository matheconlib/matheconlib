/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Stability of finite mixtures

Mixing with normalized nonnegative rows does not amplify the sum of absolute coordinate
errors in the weights. Perturbing the rows instead gives a weighted average of their
coordinate errors. These bounds apply to finite Markov transitions and garblings alike.

The statements use the existing probability carrier and an explicit sum, without introducing
a distance convention or a separate kernel API. They do not establish strict contraction,
stationary-law existence, or an ergodicity theorem.
-/

@[expose] public section

open BigOperators

namespace MathEconLib.Probability.FinDist

variable {α β : Type*} [Fintype α] [Fintype β]

/-- A fixed family of probability rows is nonexpansive in the sum of absolute mass errors. -/
theorem sum_abs_finMixture_sub_le (μ ν : FinDist β) (P : β → FinDist α) :
    (∑ a, |(finMixture μ P).pmf a - (finMixture ν P).pmf a|) ≤
      ∑ b, |μ.pmf b - ν.pmf b| := by
  calc
    (∑ a, |(finMixture μ P).pmf a - (finMixture ν P).pmf a|) =
        ∑ a, |∑ b, (μ.pmf b - ν.pmf b) * (P b).pmf a| := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [finMixture_pmf, sub_mul, Finset.sum_sub_distrib]
    _ ≤ ∑ a, ∑ b, |(μ.pmf b - ν.pmf b) * (P b).pmf a| := by
      exact Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ b, |μ.pmf b - ν.pmf b| := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      simp only [abs_mul, abs_of_nonneg ((P b).nonneg _)]
      rw [← Finset.mul_sum, (P b).sum_one, mul_one]

/-- With common mixture weights, the error is at most the expected row error. -/
theorem sum_abs_finMixture_sub_le_weighted (μ : FinDist β) (P Q : β → FinDist α) :
    (∑ a, |(finMixture μ P).pmf a - (finMixture μ Q).pmf a|) ≤
      ∑ b, μ.pmf b * (∑ a, |(P b).pmf a - (Q b).pmf a|) := by
  calc
    (∑ a, |(finMixture μ P).pmf a - (finMixture μ Q).pmf a|) =
        ∑ a, |∑ b, μ.pmf b * ((P b).pmf a - (Q b).pmf a)| := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [finMixture_pmf, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ a, ∑ b, |μ.pmf b * ((P b).pmf a - (Q b).pmf a)| := by
      exact Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ b, μ.pmf b * (∑ a, |(P b).pmf a - (Q b).pmf a|) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      simp only [abs_mul, abs_of_nonneg (μ.nonneg b), Finset.mul_sum]

end MathEconLib.Probability.FinDist
