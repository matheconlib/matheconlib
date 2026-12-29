/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Order.Monotone.Monovary
import MathEconLib.ForMathlib.WeightedSums
import Mathlib.Algebra.Order.Monovary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chebyshev's sum inequality for a finite distribution

The expectation of a product is at most the product of the expectations when the
two functions vary in opposite directions on the support. One pair of positive-mass
outcomes with strict variation in opposite directions gives a strict inequality.

Negating one function reduces the weak inequality to the association inequality.
For strictness we sum the products of the differences over pairs of outcomes,
weighted by the product of their masses.
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist

open Finset

variable {α : Type*} [Fintype α]

private noncomputable def pairContribution (p : FinDist α) (f g : α → ℝ) (x : α × α) : ℝ :=
  p.pmf x.1 * p.pmf x.2 * ((f x.1 - f x.2) * (g x.1 - g x.2))

private theorem sum_pairContribution (p : FinDist α) (f g : α → ℝ) :
    (∑ x ∈ p.support ×ˢ p.support, pairContribution p f g x) =
      2 * (p.expect (f * g) - p.expect f * p.expect g) := by
  rw [Finset.sum_product]
  calc
    _ = ∑ i ∈ p.support, ∑ j ∈ p.support,
        (p.pmf i * (p.pmf j * g j) - p.pmf i * g i * p.pmf j) * (f j - f i) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [pairContribution]
      ring
    _ = _ := by
      have hf : (∑ i ∈ p.support, p.pmf i * f i) = p.expect f := by
        simp only [p.expect_eq_sum_support, smul_eq_mul]
      have hg : (∑ i ∈ p.support, p.pmf i * g i) = p.expect g := by
        simp only [p.expect_eq_sum_support, smul_eq_mul]
      have hfg : (∑ i ∈ p.support, p.pmf i * g i * f i) = p.expect (f * g) := by
        simp only [p.expect_eq_sum_support, smul_eq_mul, Pi.mul_apply]
        apply Finset.sum_congr rfl
        intro i _
        ring
      have hcross := Finset.sum_sum_cross_mul_sub p.support p.pmf (fun i ↦ p.pmf i * g i) f
      rw [p.sum_support_pmf, one_mul, hf, hg, hfg, mul_comm (p.expect g) (p.expect f)] at hcross
      exact hcross

private theorem pairContribution_nonpos (p : FinDist α) {f g : α → ℝ}
    (hfg : AntivaryOn f g (p.support : Set α)) {i j : α}
    (hi : i ∈ p.support) (hj : j ∈ p.support) :
    pairContribution p f g (i, j) ≤ 0 := by
  apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (p.nonneg i) (p.nonneg j))
  exact hfg.sub_mul_sub_nonpos hj hi

/-- The weighted Chebyshev inequality for functions that vary in opposite directions
on the support of a finite distribution. -/
theorem expect_mul_le_mul_expect_of_antivaryOn (p : FinDist α) {f g : α → ℝ}
    (hfg : AntivaryOn f g (p.support : Set α)) :
    p.expect (f * g) ≤ p.expect f * p.expect g := by
  have expectNeg (u : α → ℝ) : p.expect (-u) = -p.expect u := by
    simp only [p.expect_eq_sum, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib]
  have h := p.mul_expect_le_expect_mul_of_monovaryOn (monovaryOn_neg_left.mpr hfg)
  have hprod : (fun a ↦ (-f) a * g a) = -(f * g) := by
    funext a
    simp only [Pi.neg_apply, Pi.mul_apply, neg_mul]
  rw [hprod, expectNeg, expectNeg, neg_mul, neg_le_neg_iff] at h
  exact h

/-- If one positive-mass pair has strictly opposite variation, the weighted
Chebyshev inequality is strict. -/
theorem expect_mul_lt_mul_expect_of_antivaryOn (p : FinDist α) {f g : α → ℝ}
    (hfg : AntivaryOn f g (p.support : Set α)) {i j : α}
    (hi : i ∈ p.support) (hj : j ∈ p.support)
    (hf : f j < f i) (hg : g i < g j) :
    p.expect (f * g) < p.expect f * p.expect g := by
  have h : (∑ x ∈ p.support ×ˢ p.support, pairContribution p f g x) <
      ∑ _ ∈ p.support ×ˢ p.support, (0 : ℝ) := by
    refine Finset.sum_lt_sum ?_ ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, ?_⟩
    · intro x hx
      rcases Finset.mem_product.mp hx with ⟨hi', hj'⟩
      exact pairContribution_nonpos p hfg hi' hj'
    · have hi' : 0 < p.pmf i := (Finset.mem_filter.mp hi).2
      have hj' : 0 < p.pmf j := (Finset.mem_filter.mp hj).2
      exact mul_neg_of_pos_of_neg (mul_pos hi' hj')
        (mul_neg_of_pos_of_neg (sub_pos.mpr hf) (sub_neg.mpr hg))
  rw [sum_pairContribution, Finset.sum_const_zero] at h
  linarith only [h]

end MathEconLib.Probability.FinDist
