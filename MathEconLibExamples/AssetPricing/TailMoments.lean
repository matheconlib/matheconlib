/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.AssetPricing.PortfolioAllocation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp tail mean and variance comparison

A capped tail law q with mass parameter τ can be removed from the prior p
and normalized on the complementary mass when τ < 1. The exact
within-component variance decomposition exposes the slack in the sharp
distribution-free mean–variance bound, including null states. No new
CVaR, distribution, or covariance carrier is introduced. This is the
moment client of the finite tail-envelope approach; auxiliary threshold
attainment is a separate theorem. Classical moment risk bounds, no novelty
claim. See Rockafellar and Uryasev (2002), DOI 10.1016/S0378-4266(02)00271-6.
-/

namespace MathEconLibExamples.TailMoments

open MathEconLib.Probability
open PortfolioAllocation
open scoped BigOperators

variable {S : Type*} [Fintype S]

@[expose] public noncomputable section

def residual (p q : FinDist S) (τ : ℝ) (ht : τ < 1)
    (hc : ∀ i, τ * q.pmf i ≤ p.pmf i) : FinDist S :=
  ⟨fun i ↦ (p.pmf i - τ * q.pmf i) / (1 - τ),
    fun i ↦ div_nonneg (sub_nonneg.mpr (hc i)) (sub_nonneg.mpr ht.le),
    by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
        p.sum_one, q.sum_one, mul_one, div_self (sub_pos.mpr ht).ne']⟩

theorem residual_positive_iff (p q : FinDist S) (τ : ℝ) (ht : τ < 1)
    (hc : ∀ i, τ * q.pmf i ≤ p.pmf i) (i : S) :
    0 < (residual p q τ ht hc).pmf i ↔ 0 < p.pmf i - τ * q.pmf i := by
  change 0 < (p.pmf i - τ * q.pmf i) / (1 - τ) ↔ _
  rw [lt_div_iff₀ (sub_pos.mpr ht), zero_mul]

/-- The capped law and its true complementary law recompose the prior. -/
theorem prior_eq_mixture (p q : FinDist S) (τ : ℝ) (hτ : 0 ≤ τ) (ht : τ < 1)
    (hc : ∀ i, τ * q.pmf i ≤ p.pmf i) :
    p = FinDist.mixture ⟨τ, hτ, ht.le⟩ q (residual p q τ ht hc) := by
  apply Subtype.ext
  funext i
  change p.pmf i = τ * q.pmf i +
    (1 - τ) * ((p.pmf i - τ * q.pmf i) / (1 - τ))
  field_simp [ne_of_gt (sub_pos.mpr ht)]
  ring

private theorem shifted_second (p : FinDist S) (x : S → ℝ) (m : ℝ) :
    p.expect (fun i ↦ (x i - m) ^ 2) = cov p x x + (p.expect x - m) ^ 2 := by
  have he : (fun i ↦ (x i - m) ^ 2) = x * x - (2 * m) • x + fun _ ↦ m ^ 2 := by
    funext i
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [he]
  change mean p _ = mean p (x * x) - mean p x * mean p x + (mean p x - m) ^ 2
  rw [map_add, map_sub, map_smul, smul_eq_mul]
  have h : mean p (fun _ ↦ m ^ 2) = m ^ 2 := p.expect_const _
  rw [h]
  ring

theorem mixture_variance (t : unitInterval) (q r : FinDist S) (x : S → ℝ) :
    cov (FinDist.mixture t q r) x x =
      (t : ℝ) * cov q x x + (1 - (t : ℝ)) * cov r x x +
        (t : ℝ) * (1 - (t : ℝ)) * (q.expect x - r.expect x) ^ 2 := by
  rw [variance_eq]
  simp only [FinDist.expect_mixture, smul_eq_mul]
  rw [shifted_second, shifted_second]
  ring

theorem variance_zero_iff (p : FinDist S) (x : S → ℝ) :
    cov p x x = 0 ↔ ∀ i, 0 < p.pmf i → x i = p.expect x := by
  rw [variance_eq, FinDist.expect_eq_sum]
  simp only [smul_eq_mul]
  constructor
  · intro hz i hp
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (p.nonneg j) (sq_nonneg (x j - p.expect x))).mp hz i (Finset.mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_left hp.ne'))
  · intro h
    apply Finset.sum_eq_zero
    intro i _
    rcases (p.nonneg i).eq_or_lt with hz | hp
    · rw [← hz, zero_mul]
    · rw [h i hp, sub_self]
      ring

/-- Exact slack decomposes into the within-tail and within-residual variances. -/
theorem tail_slack (p q : FinDist S) (x : S → ℝ) (τ : ℝ)
    (hτ : 0 ≤ τ) (ht : τ < 1) (hc : ∀ i, τ * q.pmf i ≤ p.pmf i) :
    (1 - τ) * cov p x x - τ * (q.expect x - p.expect x) ^ 2 =
      τ * (1 - τ) * cov q x x + (1 - τ) ^ 2 * cov (residual p q τ ht hc) x x := by
  let r := residual p q τ ht hc
  have hp := prior_eq_mixture p q τ hτ ht hc
  have hv : cov (FinDist.mixture ⟨τ, hτ, ht.le⟩ q r) x x =
      τ * cov q x x + (1 - τ) * cov r x x +
        τ * (1 - τ) * (q.expect x - r.expect x) ^ 2 :=
    mixture_variance (⟨τ, hτ, ht.le⟩ : unitInterval) q r x
  have hm : p.expect x = τ * q.expect x + (1 - τ) * r.expect x := by
    calc
      _ = (FinDist.mixture ⟨τ, hτ, ht.le⟩ q r).expect x := congrArg (·.expect x) hp
      _ = _ := by simpa only [smul_eq_mul] using
        FinDist.expect_mixture (⟨τ, hτ, ht.le⟩ : unitInterval) q r x
  rw [← hp] at hv
  change _ = τ * (1 - τ) * cov q x x + (1 - τ) ^ 2 * cov r x x
  rw [hv, hm]
  ring

theorem full_tail_eq (p q : FinDist S) (hc : ∀ i, q.pmf i ≤ p.pmf i) : q = p := by
  have hs : (∑ i, (p.pmf i - q.pmf i)) = 0 := by
    rw [Finset.sum_sub_distrib, p.sum_one, q.sum_one, sub_self]
  apply Subtype.ext
  funext i
  exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    sub_nonneg.mpr (hc j)).mp hs i (Finset.mem_univ i))).symm

/-- The sharp squared mean–variance envelope, including the full-tail case. -/
theorem tail_mean_variance (p q : FinDist S) (x : S → ℝ) (τ : ℝ)
    (hτ : 0 < τ) (hu : τ ≤ 1) (hc : ∀ i, τ * q.pmf i ≤ p.pmf i) :
    τ * (q.expect x - p.expect x) ^ 2 ≤ (1 - τ) * cov p x x := by
  rcases hu.eq_or_lt with he | ht
  · subst τ
    rw [full_tail_eq p q (by simpa using hc), sub_self]
    simp
  · have hs := tail_slack p q x τ hτ.le ht hc
    have hq := mul_nonneg (mul_nonneg hτ.le (sub_nonneg.mpr ht.le)) (variance_nonneg q x)
    have hr := mul_nonneg (sq_nonneg (1 - τ)) (variance_nonneg (residual p q τ ht hc) x)
    linarith only [hs, hq, hr]

/-- At a strict interior tail mass, equality holds exactly when both
component laws have constant losses on their own positive-mass supports. -/
theorem tail_equality_iff (p q : FinDist S) (x : S → ℝ) (τ : ℝ)
    (hτ : 0 < τ) (ht : τ < 1) (hc : ∀ i, τ * q.pmf i ≤ p.pmf i) :
    τ * (q.expect x - p.expect x) ^ 2 = (1 - τ) * cov p x x ↔
      (∀ i, 0 < q.pmf i → x i = q.expect x) ∧
      (∀ i, 0 < p.pmf i - τ * q.pmf i →
        x i = (residual p q τ ht hc).expect x) := by
  let r := residual p q τ ht hc
  have hs := tail_slack p q x τ hτ.le ht hc
  have eqr : (∀ i, 0 < p.pmf i - τ * q.pmf i → x i = r.expect x) ↔
      (∀ i, 0 < r.pmf i → x i = r.expect x) := by
    constructor
    · intro h i hi
      exact h i ((residual_positive_iff p q τ ht hc i).mp hi)
    · intro h i hi
      exact h i ((residual_positive_iff p q τ ht hc i).mpr hi)
  change _ ↔ _ ∧ (∀ i, 0 < p.pmf i - τ * q.pmf i → x i = r.expect x)
  rw [eqr, ← variance_zero_iff q x, ← variance_zero_iff r x]
  have hq : 0 ≤ τ * (1 - τ) * cov q x x :=
    mul_nonneg (mul_nonneg hτ.le (sub_nonneg.mpr ht.le)) (variance_nonneg q x)
  have hr : 0 ≤ (1 - τ) ^ 2 * cov r x x :=
    mul_nonneg (sq_nonneg _) (variance_nonneg r x)
  constructor
  · intro h
    have hsum : τ * (1 - τ) * cov q x x + (1 - τ) ^ 2 * cov r x x = 0 := by
      linarith only [hs, h]
    have hzq : τ * (1 - τ) * cov q x x = 0 := by linarith only [hsum, hq, hr]
    have hzr : (1 - τ) ^ 2 * cov r x x = 0 := by linarith only [hsum, hq, hr]
    exact ⟨(mul_eq_zero.mp hzq).resolve_left (mul_pos hτ (sub_pos.mpr ht)).ne',
      (mul_eq_zero.mp hzr).resolve_left (pow_pos (sub_pos.mpr ht) _).ne'⟩
  · rintro ⟨h₁, h₂⟩
    change _ = τ * (1 - τ) * cov q x x + (1 - τ) ^ 2 * cov r x x at hs
    rw [h₁, h₂, mul_zero, mul_zero, add_zero] at hs
    linarith only [hs]

end
end MathEconLibExamples.TailMoments
