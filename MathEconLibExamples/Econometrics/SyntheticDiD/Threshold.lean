/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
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
open BigOperators MathEconLib.Probability
namespace MathEconLib.Examples.Econometrics.SyntheticDiD
variable {I J : Type*} [Fintype I] [Fintype J]

/-- A quadratic nonnegative on right-hand feasible steps has nonnegative slope. -/
private theorem nonneg_slope (A B : ℝ)
    (h : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ s * A + s^2 * B) : 0 ≤ A := by
  by_contra hn
  have ha : A < 0 := lt_of_not_ge hn
  let d := |A| + |B| + 1
  have hd : 0 < d := by dsimp [d]; positivity
  have hAd : -A ≤ d := by dsimp [d]; linarith [neg_le_abs A, abs_nonneg B]
  have hBd : B ≤ d := by dsimp [d]; linarith [le_abs_self B, abs_nonneg A]
  let s := -A / (2 * d)
  have hs : 0 < s := div_pos (neg_pos.mpr ha) (by positivity)
  have hs1 : s ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * d)).mpr
    linarith
  have hsd : s * (2 * d) = -A := by
    dsimp [s]
    exact div_mul_cancel₀ _ (ne_of_gt (by positivity : 0 < 2 * d))
  have hb : s * B ≤ s * d := mul_le_mul_of_nonneg_left hBd hs.le
  have hh := h s hs.le hs1
  have hh' : 0 ≤ s * (A + s * B) := by nlinarith [hh]
  have hh'' : 0 ≤ A + s * B := nonneg_of_mul_nonneg_right hh' hs
  nlinarith [hsd]

/-- Every optimal fit has a centered residual, including an empty observation axis. -/
theorem IsFit.sum_residual_eq_zero (x : I → J → ℝ) (y : J → ℝ) (ridge : ℝ)
    {w : FinDist I} {a : ℝ} (hw : IsFit x y ridge w a) :
    ∑ j, (a + w.expect (fun i ↦ x i j) - y j) = 0 := by
  cases isEmpty_or_nonempty J with
  | inl h => simp
  | inr h =>
    have hp := hw w (intercept x y w)
    rw [loss_eq_profile x y ridge w a] at hp
    have hn : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
    have hz : a = intercept x y w := by
      have hs : (a - intercept x y w)^2 = 0 := by
        nlinarith [sq_nonneg (a - intercept x y w)]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
    rw [hz]
    exact sum_residual_intercept x y w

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
  apply sub_nonneg.mp
  apply nonneg_slope _ ((∑ j, (v.expect (fun i ↦ x i j) -
        w.expect (fun i ↦ x i j))^2) + ridge * ∑ i, (v.pmf i - w.pmf i)^2)
  intro s hs hs1
  have hh := hw (FinDist.mixture ⟨s, hs, hs1⟩ v w) a
  have he := loss_mixture_step x y ridge w v a ⟨s, hs, hs1⟩
  dsimp only at he
  linarith

/-- At every optimum a common multiplier bounds all coordinates and equals
those on the support. Necessity does not require a sign restriction on ridge. -/
theorem IsFit.support_kkt (x : I → J → ℝ) (y : J → ℝ) (ridge : ℝ)
    {w : FinDist I} {a : ℝ} (hw : IsFit x y ridge w a) :
    ∃ t : ℝ,
      (∀ i, t ≤ (∑ j, (a + w.expect (fun k ↦ x k j) - y j) * x i j) + ridge * w.pmf i) ∧
      (∀ i, 0 < w.pmf i →
        (∑ j, (a + w.expect (fun k ↦ x k j) - y j) * x i j) + ridge * w.pmf i = t) := by
  classical
  let g := weightGradient x y ridge w a
  have hl : ∀ i, w.expect g ≤ g i := by
    intro i
    have hh := hw.expect_gradient_le x y ridge (FinDist.pure i)
    rwa [FinDist.expect_pure] at hh
  have he : ∀ i, 0 < w.pmf i → g i = w.expect g := by
    intro i hi
    have hn : ∀ k ∈ Finset.univ, 0 ≤ w.pmf k * (g k - w.expect g) :=
      fun k _ ↦ mul_nonneg (w.nonneg k) (sub_nonneg.mpr (hl k))
    have hz : (∑ k, w.pmf k * (g k - w.expect g)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, w.sum_one, one_mul]
      change w.expect g - w.expect g = 0
      ring
    have hh := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hz i (Finset.mem_univ i)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hi.ne')
  refine ⟨w.expect g / 2, ?_, ?_⟩
  · intro i
    have hh := hl i
    change w.expect g ≤ 2 * ((∑ j, (a + w.expect (fun k ↦ x k j) - y j) * x i j) +
      ridge * w.pmf i) at hh
    linarith
  · intro i hi
    have hh := he i hi
    change 2 * ((∑ j, (a + w.expect (fun k ↦ x k j) - y j) * x i j) +
      ridge * w.pmf i) = w.expect g at hh
    linarith

/-- Support KKT suffices on every simplex face, including zero ridge. -/
theorem isFit_of_support_kkt (x : I → J → ℝ) (y : J → ℝ) {ridge : ℝ}
    (hr : 0 ≤ ridge) (w : FinDist I) (a t : ℝ)
    (hcenter : ∑ j, (a + w.expect (fun i ↦ x i j) - y j) = 0)
    (hlower : ∀ i, t ≤ (∑ j, (a + w.expect (fun k ↦ x k j) - y j) * x i j) +
      ridge * w.pmf i)
    (hsupport : ∀ i, 0 < w.pmf i →
      (∑ j, (a + w.expect (fun k ↦ x k j) - y j) * x i j) + ridge * w.pmf i = t) :
    IsFit x y ridge w a := by
  apply isFit_of_gradient_bound x y hr w a (2 * t) hcenter
  · intro i
    unfold weightGradient
    linarith [hlower i]
  · have he : w.expect (weightGradient x y ridge w a) = w.expect (fun _ ↦ 2 * t) := by
      rw [FinDist.expect_eq_sum, FinDist.expect_eq_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : 0 < w.pmf i
      · simp only [smul_eq_mul, weightGradient, hsupport i hi]
      · have hz : w.pmf i = 0 := le_antisymm (le_of_not_gt hi) (w.nonneg i)
        simp only [hz, zero_smul]
    rw [he, w.expect_const]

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
