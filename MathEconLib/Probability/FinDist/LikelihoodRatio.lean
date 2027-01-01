/-
Copyright (c) 2026 Yoon-Jong Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoon-Jong Lee
-/
module

public import MathEconLib.ForMathlib.Order.LikelihoodRatioComposition
public import MathEconLib.Probability.FinDist.Expect

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Likelihood-ratio order for finite distributions and mixtures

Mixing two likelihood-ratio-ordered finite distributions through a rowwise
likelihood-ratio-ordered finite transition preserves `LikelihoodRatioLEOn`. This specializes the
division-free finite Cauchy–Binet 2×2 composition lemma in
`MathEconLib.ForMathlib.Order.LikelihoodRatioComposition` to `FinDist.finMixture`, with no
full-support, positive-mass, or measurable-space hypotheses.

On a finite linear order, `FinDist.expect_le_expect_of_likelihoodRatioLEOn` also compares
expectations of every monotone real payoff directly, without requiring `MeasurableSpace` or
`MeasurableSingletonClass`. The measure-level `StochasticLE` bridge remains in
`MathEconLib.Probability.FinDist.StochasticDominance`.

## Main statements

* `FinDist.likelihoodRatioLEOn_finMixture`: Rowwise LR-ordered finite transitions preserve
  `LikelihoodRatioLEOn` under `FinDist.finMixture`.
* `FinDist.likelihoodRatioLEOn_finMixture_rows`: Composing two rowwise LR-ordered finite
  transitions yields a rowwise LR-ordered transition.
* `FinDist.likelihoodRatioLEOn_iterate_finMixture`: Iterating a rowwise LR-ordered finite
  transition preserves `LikelihoodRatioLEOn` at every finite horizon.
* `FinDist.expect_le_expect_of_likelihoodRatioLEOn`: Direct finite expectation comparison for
  monotone real payoffs under `LikelihoodRatioLEOn`, with no measurable-space assumption.

## Tags

likelihood ratio order, finite distributions, finite mixtures, total positivity
-/

@[expose] public section

open BigOperators

namespace MathEconLib.Probability.FinDist

/-- A rowwise likelihood-ratio-ordered finite transition preserves the likelihood-ratio order
of initial distributions under `FinDist.finMixture`.

No positive-mass, full-support, or measurable-space assumptions are required. -/
theorem likelihoodRatioLEOn_finMixture {ι α : Type*} [Fintype ι] [LinearOrder ι]
    [Fintype α] [Preorder α] {p q : FinDist ι}
    (h : LikelihoodRatioLEOn p.pmf q.pmf) (P : ι → FinDist α)
    (hP : ∀ i j : ι, i ≤ j → LikelihoodRatioLEOn (P i).pmf (P j).pmf) :
    LikelihoodRatioLEOn (finMixture p P).pmf (finMixture q P).pmf :=
  h.sum_mul hP

/-- Composing two rowwise likelihood-ratio-ordered finite transitions via `FinDist.finMixture`
produces a rowwise likelihood-ratio-ordered transition. -/
theorem likelihoodRatioLEOn_finMixture_rows {ι β α : Type*} [Preorder ι]
    [Fintype β] [LinearOrder β] [Fintype α] [Preorder α]
    (P : ι → FinDist β) (Q : β → FinDist α)
    (hP : ∀ i j : ι, i ≤ j → LikelihoodRatioLEOn (P i).pmf (P j).pmf)
    (hQ : ∀ b₁ b₂ : β, b₁ ≤ b₂ → LikelihoodRatioLEOn (Q b₁).pmf (Q b₂).pmf)
    (i j : ι) (hij : i ≤ j) :
    LikelihoodRatioLEOn (finMixture (P i) Q).pmf (finMixture (P j) Q).pmf :=
  likelihoodRatioLEOn_finMixture (hP i j hij) Q hQ

/-- Under a rowwise likelihood-ratio-ordered transition on a finite linearly ordered state space,
the likelihood-ratio order of initial laws is preserved after every finite number of transitions,
including zero. -/
theorem likelihoodRatioLEOn_iterate_finMixture {α : Type*} [Fintype α] [LinearOrder α]
    {p q : FinDist α} (h : LikelihoodRatioLEOn p.pmf q.pmf) (P : α → FinDist α)
    (hP : ∀ i j : α, i ≤ j → LikelihoodRatioLEOn (P i).pmf (P j).pmf) (n : ℕ) :
    LikelihoodRatioLEOn (((fun d : FinDist α ↦ finMixture d P)^[n]) p).pmf
      (((fun d : FinDist α ↦ finMixture d P)^[n]) q).pmf := by
  induction n with
  | zero => exact h
  | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact likelihoodRatioLEOn_finMixture ih P hP

/-- **Direct finite expectation comparison under likelihood-ratio order.**
If `p ≤lr q` on a finite linearly ordered outcome type, then every monotone real payoff has a
weakly larger expectation under `q` than under `p`.

Unlike `FinDist.stochasticLE_toMeasure_of_likelihoodRatioLE`, this finite lemma requires neither
`MeasurableSpace` nor `MeasurableSingletonClass`. -/
theorem expect_le_expect_of_likelihoodRatioLEOn {α : Type*} [Fintype α] [LinearOrder α]
    {p q : FinDist α} (h : LikelihoodRatioLEOn p.pmf q.pmf) {u : α → ℝ} (hu : Monotone u) :
    p.expect u ≤ q.expect u := by
  have hid := sum_mul_twoMinor_eq Finset.univ p.pmf q.pmf (fun _ ↦ (1 : ℝ)) u
  simp only [mul_one, one_mul, p.sum_one, q.sum_one] at hid
  have hexp (d : FinDist α) : ∑ j, d.pmf j * u j = d.expect u := by
    simp only [expect_eq_sum, smul_eq_mul]
  rw [hexp q, hexp p] at hid
  have hnonneg :
      0 ≤ ∑ i : α, ∑ j ∈ Finset.univ with i < j,
        (p.pmf i * q.pmf j - p.pmf j * q.pmf i) * (u j - u i) := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦ ?_
    have hij : i ≤ j := le_of_lt (Finset.mem_filter.mp hj).2
    exact mul_nonneg (by linarith [h hij]) (sub_nonneg.mpr (hu hij))
  linarith

end MathEconLib.Probability.FinDist
