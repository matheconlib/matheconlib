/-
Copyright (c) 2026 Victor H. Aguiar, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar, Bo Cowgill
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.Optimality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Support and positive-part optimality certificates
Every excluded coordinate must satisfy the entry inequality. These are exact
real certificates; numerical verification remains a separate obligation.
-/

@[expose] public section
open BigOperators MathEconLib.Probability MathEconLib.Statistics MathEconLib.Optimization
namespace MathEconLib.Examples.Econometrics.SyntheticDiD
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Every optimal fit has a centered residual, including an empty observation axis. -/
theorem IsFit.sum_residual_eq_zero (x : I → J → ℝ) (y : J → ℝ) (ridge : ℝ)
    {w : FinDist I} {a : ℝ} (hw : IsFit x y ridge w a) :
    ∑ j, (a + w.expect (fun i ↦ x i j) - y j) = 0 := by
  exact ((Profile.isFit_iff x y ridge w a).1 hw).1

/-- Exact objective expansion along a feasible simplex segment. -/
theorem loss_mixture_step (x : I → J → ℝ) (y : J → ℝ) (ridge : ℝ)
    (w v : FinDist I) (a : ℝ) (s : unitInterval) :
    loss x y ridge (FinDist.mixture s v w) a - loss x y ridge w a =
      (s : ℝ) * (v.expect (weightGradient x y ridge w a) -
        w.expect (weightGradient x y ridge w a)) +
      (s : ℝ)^2 * ((∑ j, (v.expect (fun i ↦ x i j) -
        w.expect (fun i ↦ x i j))^2) + ridge * ∑ i, (v.pmf i - w.pmf i)^2) := by
  have hg := gradient_pairing x y ridge w v a
  have he (j : J) :
      (a + (FinDist.mixture s v w).expect (fun i ↦ x i j) - y j)^2 -
      (a + w.expect (fun i ↦ x i j) - y j)^2 =
      2 * (s : ℝ) * ((a + w.expect (fun i ↦ x i j) - y j) *
        (v.expect (fun i ↦ x i j) - w.expect (fun i ↦ x i j))) +
      (s : ℝ)^2 * (v.expect (fun i ↦ x i j) - w.expect (fun i ↦ x i j))^2 := by
    rw [FinDist.expect_mixture]
    simp only [smul_eq_mul]
    ring
  have hp (i : I) : ((FinDist.mixture s v w).pmf i)^2 - (w.pmf i)^2 =
      2 * (s : ℝ) * (w.pmf i * (v.pmf i - w.pmf i)) +
      (s : ℝ)^2 * (v.pmf i - w.pmf i)^2 := by
    change ((s : ℝ) * v.pmf i + (1 - (s : ℝ)) * w.pmf i)^2 - _ = _
    ring
  have heS := congrArg (fun f : J → ℝ ↦ ∑ j, f j) (funext he)
  have hpS := congrArg (fun f : I → ℝ ↦ ∑ i, f i) (funext hp)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at heS hpS
  have hg' : v.expect (weightGradient x y ridge w a) -
      w.expect (weightGradient x y ridge w a) =
      2 * (∑ j, (a + w.expect (fun i ↦ x i j) - y j) *
        (v.expect (fun i ↦ x i j) - w.expect (fun i ↦ x i j))) +
      2 * ridge * ∑ i, w.pmf i * (v.pmf i - w.pmf i) := by
    have hj : (∑ j, (a + w.expect (fun i ↦ x i j) - y j) *
        (v.expect (fun i ↦ x i j) - w.expect (fun i ↦ x i j))) =
        -(∑ j, (a + w.expect (fun i ↦ x i j) - y j) *
        (w.expect (fun i ↦ x i j) - v.expect (fun i ↦ x i j))) := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intros; ring
    have hi : (∑ i, w.pmf i * (v.pmf i - w.pmf i)) =
        -(∑ i, w.pmf i * (w.pmf i - v.pmf i)) := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intros; ring
    rw [hj, hi]
    linarith
  rw [hg']
  unfold loss
  linear_combination heS + ridge * hpS

/-- Every feasible simplex direction has nonnegative first-order loss at an optimum. -/
theorem IsFit.expect_gradient_le (x : I → J → ℝ) (y : J → ℝ) (ridge : ℝ)
    {w : FinDist I} {a : ℝ} (hw : IsFit x y ridge w a) (v : FinDist I) :
    w.expect (weightGradient x y ridge w a) ≤ v.expect (weightGradient x y ridge w a) := by
  obtain ⟨hc, h⟩ := (Profile.isFit_iff x y ridge w a).1 hw
  have hi := SimplexLeastSquares.expect_partialDeriv_le h
  rw [partialDeriv_centered x y ridge w a hc] at hi
  exact (v.expect_const _).symm.le.trans (v.expect_mono _ _ hi)

/-- At every optimum a common multiplier bounds all coordinates and equals
those on the support. Necessity does not require a sign restriction on ridge. -/
theorem IsFit.support_kkt (x : I → J → ℝ) (y : J → ℝ) (ridge : ℝ)
    {w : FinDist I} {a : ℝ} (hw : IsFit x y ridge w a) :
    ∃ t : ℝ,
      (∀ i, t ≤ (∑ j, (a + w.expect (fun k ↦ x k j) - y j) * x i j) + ridge * w.pmf i) ∧
      (∀ i, 0 < w.pmf i →
        (∑ j, (a + w.expect (fun k ↦ x k j) - y j) * x i j) + ridge * w.pmf i = t) := by
  obtain ⟨hc, h⟩ := (Profile.isFit_iff x y ridge w a).1 hw
  have hi := SimplexLeastSquares.expect_partialDeriv_le h
  rw [partialDeriv_centered x y ridge w a hc] at hi
  obtain ⟨t, ht⟩ := SimplexQuadratic.expect_le_iff_exists.mp hi
  unfold weightGradient at ht
  exact ⟨t / 2, fun i ↦ by linarith [(ht i).1], fun i hpos ↦ by linarith [(ht i).2 hpos]⟩

/-- Support KKT suffices on every simplex face, including zero ridge. -/
theorem isFit_of_support_kkt (x : I → J → ℝ) (y : J → ℝ) {ridge : ℝ}
    (hr : 0 ≤ ridge) (w : FinDist I) (a t : ℝ)
    (hcenter : ∑ j, (a + w.expect (fun i ↦ x i j) - y j) = 0)
    (hlower : ∀ i, t ≤ (∑ j, (a + w.expect (fun k ↦ x k j) - y j) * x i j) +
      ridge * w.pmf i)
    (hsupport : ∀ i, 0 < w.pmf i →
      (∑ j, (a + w.expect (fun k ↦ x k j) - y j) * x i j) + ridge * w.pmf i = t) :
    IsFit x y ridge w a := by
  apply (Profile.isFit_iff x y ridge w a).2
  refine ⟨hcenter, (SimplexLeastSquares.forall_loss_le_iff_exists (fun _ ↦ hr)).2 ?_⟩
  rw [partialDeriv_centered x y ridge w a hcenter]
  refine ⟨2 * t, fun i ↦ ?_⟩
  unfold weightGradient
  exact ⟨by linarith [hlower i], fun hi ↦ by rw [hsupport i hi]⟩

/-- The positive-part formula implies global optimality for positive ridge. -/
theorem isFit_of_threshold (x : I → J → ℝ) (y : J → ℝ) {ridge : ℝ}
    (hr : 0 < ridge) (w : FinDist I) (a t : ℝ)
    (hcenter : ∑ j, (a + w.expect (fun i ↦ x i j) - y j) = 0)
    (hthreshold : ∀ i, ridge * w.pmf i =
      max 0 (t - ∑ j, (a + w.expect (fun k ↦ x k j) - y j) * x i j)) :
    IsFit x y ridge w a := by
  apply isFit_of_support_kkt x y hr.le w a t hcenter
  · intro i
    have h := le_max_right (0 : ℝ)
      (t - ∑ j, (a + w.expect (fun k ↦ x k j) - y j) * x i j)
    rw [← hthreshold i] at h
    linarith
  · intro i hi
    have hp := mul_pos hr hi
    rw [hthreshold i] at hp
    have hs : 0 ≤ t - ∑ j, (a + w.expect (fun k ↦ x k j) - y j) * x i j := by
      by_contra hn
      rw [max_eq_left (le_of_not_ge hn)] at hp
      exact lt_irrefl _ hp
    have ht := hthreshold i
    rw [max_eq_right hs] at ht
    linarith

/-- Exact support KKT characterization, valid also for unregularized time weights. -/
theorem isFit_iff_support_kkt (x : I → J → ℝ) (y : J → ℝ) {ridge : ℝ}
    (hr : 0 ≤ ridge) (w : FinDist I) (a : ℝ) :
    IsFit x y ridge w a ↔
      (∑ j, (a + w.expect (fun i ↦ x i j) - y j) = 0) ∧
      ∃ t : ℝ,
        (∀ i, t ≤ (∑ j, (a + w.expect (fun k ↦ x k j) - y j) * x i j) + ridge * w.pmf i) ∧
        (∀ i, 0 < w.pmf i →
          (∑ j, (a + w.expect (fun k ↦ x k j) - y j) * x i j) + ridge * w.pmf i = t) := by
  constructor
  · intro hw
    exact ⟨hw.sum_residual_eq_zero x y ridge, hw.support_kkt x y ridge⟩
  · rintro ⟨hc, t, hl, hs⟩
    exact isFit_of_support_kkt x y hr w a t hc hl hs

/-- Positive ridge yields the positive-part characterization on every face. -/
theorem isFit_iff_threshold (x : I → J → ℝ) (y : J → ℝ) {ridge : ℝ}
    (hr : 0 < ridge) (w : FinDist I) (a : ℝ)
    (hcenter : ∑ j, (a + w.expect (fun i ↦ x i j) - y j) = 0) :
    IsFit x y ridge w a ↔ ∃ t : ℝ, ∀ i, ridge * w.pmf i =
      max 0 (t - ∑ j, (a + w.expect (fun k ↦ x k j) - y j) * x i j) := by
  constructor
  · intro hw
    obtain ⟨t, hl, hs⟩ := hw.support_kkt x y ridge
    refine ⟨t, fun i ↦ ?_⟩
    by_cases hi : 0 < w.pmf i
    · have he := hs i hi
      have hp := mul_pos hr hi
      rw [max_eq_right (by linarith)]
      linarith
    · have hz : w.pmf i = 0 := le_antisymm (le_of_not_gt hi) (w.nonneg i)
      have hh := hl i
      rw [hz, mul_zero] at hh ⊢
      rw [max_eq_left (by linarith)]
  · rintro ⟨t, ht⟩
    exact isFit_of_threshold x y hr w a t hcenter ht

end MathEconLib.Examples.Econometrics.SyntheticDiD
