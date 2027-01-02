/-
Copyright (c) 2026 Robert Kirkby, Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby, Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.MixtureStability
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
Adapted from the source estimate via pairwise row overlap, with normalized finite rows and
different source and target types. The coordinate-dependent floor generalizes its constant
floor; the source's estimate is recovered by taking a constant floor.
The weighted perturbation bound was derived independently.

Thomas J. Sargent and John Stachurski, *Dynamic Programming*, Volume 1,
Exercise 3.1.7 (p. 89), as cited in the source. Only the one-step estimate is adapted.
-/

@[expose] public section

open BigOperators

namespace MathEconLib.Probability.FinDist

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Twice the shared mass is exactly the part missing from maximal L1 distance. -/
theorem sum_abs_sub_eq_two_mul_one_sub_overlap (p q : FinDist α) :
    (∑ a, |p.pmf a - q.pmf a|) = 2 * (1 - ∑ a, min (p.pmf a) (q.pmf a)) := by
  calc
    _ = ∑ a, (p.pmf a + q.pmf a - 2 * min (p.pmf a) (q.pmf a)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rcases le_total (p.pmf a) (q.pmf a) with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, p.sum_one, q.sum_one]
      ring

/-- Pairwise overlap characterizes the best contraction bound, even when no
single positive mass is shared by every row. -/
theorem dobrushin_le_iff_overlap [Nonempty β] (P : β → FinDist α) (c : ℝ) :
    dobrushin P ≤ c ↔ ∀ i j, 1 - c ≤ ∑ a, min ((P i).pmf a) ((P j).pmf a) := by
  unfold dobrushin
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), Finset.sup'_le_iff]
  constructor
  · intro h i j
    have h' := h (i, j) (Finset.mem_univ _)
    change (∑ a, |(P i).pmf a - (P j).pmf a|) ≤ c * 2 at h'
    rw [sum_abs_sub_eq_two_mul_one_sub_overlap] at h'
    linarith
  · rintro h ⟨i, j⟩ _
    change (∑ a, |(P i).pmf a - (P j).pmf a|) ≤ c * 2
    rw [sum_abs_sub_eq_two_mul_one_sub_overlap]
    linarith [h i j]

/-- A signed common floor bounds the sharp coefficient by the residual row mass. -/
theorem dobrushin_le_of_lowerBound [Nonempty β] (P : β → FinDist α) (l : α → ℝ)
    (h : ∀ b a, l a ≤ (P b).pmf a) : dobrushin P ≤ 1 - ∑ a, l a := by
  rw [dobrushin_le_iff_overlap, sub_sub_cancel]
  exact fun i j => Finset.sum_le_sum fun a _ => le_min (h i a) (h j a)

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
  have : Nonempty β := by
    obtain ⟨i, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show (∑ i, μ.pmf i) ≠ 0 by rw [μ.sum_one]; exact one_ne_zero)
    exact ⟨i⟩
  exact ((isLeast_finMixture_lipschitz_rowDiameter P).1.2 μ ν).trans
    (mul_le_mul_of_nonneg_right (dobrushin_le_of_lowerBound P l h)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))

/-- Dobrushin's constant-floor estimate, valid also for rectangular families of rows. -/
theorem sum_abs_finMixture_sub_le_of_uniformLowerBound
    (μ ν : FinDist β) (P : β → FinDist α) (ε : ℝ)
    (h : ∀ b a, ε ≤ (P b).pmf a) :
    (∑ a, |(finMixture μ P).pmf a - (finMixture ν P).pmf a|) ≤
      (1 - Fintype.card α * ε) * (∑ b, |μ.pmf b - ν.pmf b|) := by
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    sum_abs_finMixture_sub_le_of_lowerBound μ ν P (fun _ => ε) h

/-- A fixed family of probability rows is nonexpansive in the sum of absolute mass errors. -/
theorem sum_abs_finMixture_sub_le (μ ν : FinDist β) (P : β → FinDist α) :
    (∑ a, |(finMixture μ P).pmf a - (finMixture ν P).pmf a|) ≤
      ∑ b, |μ.pmf b - ν.pmf b| := by
  simpa using sum_abs_finMixture_sub_le_of_uniformLowerBound μ ν P 0
    (fun b a => (P b).nonneg a)

end MathEconLib.Probability.FinDist
