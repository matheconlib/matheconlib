/-
Copyright (c) 2026 Robert Kirkby, Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby, Sven Benson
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
a distance convention or a separate kernel API. A common coordinatewise lower bound gives
an error coefficient `1 - ∑ a, l a`. It is nonnegative by row normalization and is strictly
less than one when the total lower-bound mass is positive. A signed lower bound is allowed;
if its total mass is negative, the estimate need not improve on nonexpansiveness.
These are one-step estimates, not stationary-law existence or ergodicity theorems.

## References and provenance

Robert Kirkby (2026), LeanEconomics/DynamicProgramming,
`SargentStachurski.MarkovDynamics.l1_vecMul_le`, at revision
[0d9ef27](https://github.com/LeanEconomics/DynamicProgramming/blob/0d9ef27d23dede6661b9ffeb71d653cf37a426cc/FiniteStates/MarkovDynamics/MarkovDynamics/PositiveChains.lean#L67-L94).
Adapted from the source's zero-sum subtraction proof, with normalized finite rows and
different source and target types. The coordinate-dependent floor generalizes its constant
floor; the source's estimate is recovered by taking a constant floor. The earlier two
bounds in this module were independently derived.

Thomas J. Sargent and John Stachurski, *Dynamic Programming*, Volume 1,
Exercise 3.1.7 (p. 89), as cited in the source. Only the one-step estimate is adapted.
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

/-- A common lower envelope of the rows bounds the absolute mass discrepancy by the
remaining row mass times the input discrepancy. The envelope may be signed and need not
be normalized. Positive total envelope mass gives strict contraction for a self-map. -/
theorem sum_abs_finMixture_sub_le_of_lowerBound
    (μ ν : FinDist β) (P : β → FinDist α) (l : α → ℝ)
    (h : ∀ b a, l a ≤ (P b).pmf a) :
    (∑ a, |(finMixture μ P).pmf a - (finMixture ν P).pmf a|) ≤
      (1 - ∑ a, l a) * (∑ b, |μ.pmf b - ν.pmf b|) := by
  have hzero : ∑ b, (μ.pmf b - ν.pmf b) = 0 := by
    rw [Finset.sum_sub_distrib, μ.sum_one, ν.sum_one, sub_self]
  have hkey (a : α) :
      (finMixture μ P).pmf a - (finMixture ν P).pmf a =
        ∑ b, (μ.pmf b - ν.pmf b) * ((P b).pmf a - l a) := by
    calc
      (finMixture μ P).pmf a - (finMixture ν P).pmf a =
          ∑ b, (μ.pmf b - ν.pmf b) * (P b).pmf a := by
        simp only [finMixture_pmf, sub_mul, Finset.sum_sub_distrib]
      _ = _ := by
        symm
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [← Finset.sum_mul, hzero, zero_mul, sub_zero]
  have hrow (b : β) : ∑ a, ((P b).pmf a - l a) = 1 - ∑ a, l a := by
    rw [Finset.sum_sub_distrib, (P b).sum_one]
  calc
    (∑ a, |(finMixture μ P).pmf a - (finMixture ν P).pmf a|) ≤
        ∑ a, ∑ b, |μ.pmf b - ν.pmf b| * ((P b).pmf a - l a) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [hkey]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro b _
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (h b a))]
    _ = ∑ b, |μ.pmf b - ν.pmf b| * (1 - ∑ a, l a) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [← Finset.mul_sum, hrow]
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

/-- Dobrushin's constant-floor estimate, valid also for rectangular families of rows. -/
theorem sum_abs_finMixture_sub_le_of_uniformLowerBound
    (μ ν : FinDist β) (P : β → FinDist α) (ε : ℝ)
    (h : ∀ b a, ε ≤ (P b).pmf a) :
    (∑ a, |(finMixture μ P).pmf a - (finMixture ν P).pmf a|) ≤
      (1 - Fintype.card α * ε) * (∑ b, |μ.pmf b - ν.pmf b|) := by
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    sum_abs_finMixture_sub_le_of_lowerBound μ ν P (fun _ => ε) h

end MathEconLib.Probability.FinDist
