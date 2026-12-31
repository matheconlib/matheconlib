/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Permutation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Neyman variance for a completely randomized experiment

Fix two potential outcomes per unit and permute units uniformly into a nonempty
treatment arm and a nonempty control arm. Treatment-effect heterogeneity reduces
the randomization variance by exactly the population variance of effects divided by N.
The usual observable estimator omits that term in expectation.

See Imbens and Rubin (2015), Causal Inference for Statistics, Social, and Biomedical
Sciences, Chapter 6.
-/

@[expose] public noncomputable section

namespace MathEconLib.CausalInference.Neyman

open Finset MathEconLib.Probability.FinDist MathEconLib.Probability.FinDist.Permutation

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem cov_sub (x y : I → ℝ) :
    popCov (x - y) (x - y) = popCov x x + popCov y y - 2 * popCov x y := by
  have h (i : I) : centered (x - y) i = centered x i - centered y i := by
    simp only [centered, Pi.sub_apply, sum_sub_distrib, sub_div]
    ring
  have he (i : I) : centered (x - y) i * centered (x - y) i =
      centered x i * centered x i + centered y i * centered y i -
        2 * (centered x i * centered y i) := by
    rw [h]
    ring
  unfold popCov
  simp_rw [he]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum]
  ring

/-- Difference in the two observed means minus the population average effect. -/
def error (s : Finset I) (x y : I → ℝ) (π : Equiv.Perm I) : ℝ :=
  (∑ i ∈ s, x (π i)) / s.card - (∑ i ∈ sᶜ, y (π i)) / sᶜ.card -
    (∑ i, (x i - y i)) / Fintype.card I

theorem error_eq (s : Finset I) (x y : I → ℝ) (π : Equiv.Perm I) :
    error s x y π = meanError s x π - meanError sᶜ y π := by
  simp only [error, meanError, sum_sub_distrib, sub_div]
  ring

/-- Exact mean squared error, including experiments with just one unit in an arm. -/
theorem differenceInMeans_variance (s : Finset I) (hs : s.Nonempty) (hc : sᶜ.Nonempty)
    (x y : I → ℝ) :
    uniform.expect (fun π ↦ error s x y π ^ 2) =
      popCov x x / s.card + popCov y y / sᶜ.card -
        popCov (x - y) (x - y) / Fintype.card I := by
  have hn : 1 < Fintype.card I := by
    have h := hs.card_pos
    have h' := hc.card_pos
    rw [card_compl] at h'
    omega
  have e (π : Equiv.Perm I) : error s x y π ^ 2 =
      (meanError s x π ^ 2 + meanError sᶜ y π ^ 2) -
        2 * (meanError s x π * meanError sᶜ y π) := by
    rw [error_eq]
    ring
  simp_rw [e]
  rw [expect_sub, show uniform.expect (fun π ↦ meanError s x π ^ 2 + meanError sᶜ y π ^ 2) =
      uniform.expect (fun π ↦ meanError s x π ^ 2) +
        uniform.expect (fun π ↦ meanError sᶜ y π ^ 2) from
          uniform.expect_add (fun π ↦ meanError s x π ^ 2) (fun π ↦ meanError sᶜ y π ^ 2),
    show uniform.expect (fun π ↦ 2 * (meanError s x π * meanError sᶜ y π)) =
      2 * uniform.expect (fun π ↦ meanError s x π * meanError sᶜ y π) from
        uniform.expect_smul 2 (fun π ↦ meanError s x π * meanError sᶜ y π),
    variance_mean s hs x hn, variance_mean _ hc y hn, covariance_means s _ hs hc x y hn,
    inter_compl, card_empty, Nat.cast_zero, zero_div, cov_sub]
  ring

/-- The observable Neyman estimator uses only outcomes in their assigned arms. -/
def estimate (s : Finset I) (x y : I → ℝ) (π : Equiv.Perm I) : ℝ :=
  sampleVariance s x π / s.card + sampleVariance sᶜ y π / sᶜ.card

/-- The exact bias of the variance estimator under random assignment. -/
theorem estimate_bias (s : Finset I) (hs : 1 < s.card) (hc : 1 < sᶜ.card) (x y : I → ℝ) :
    uniform.expect (estimate s x y) - uniform.expect (fun π ↦ error s x y π ^ 2) =
      popCov (x - y) (x - y) / Fintype.card I := by
  rw [differenceInMeans_variance s (card_pos.mp (by omega)) (card_pos.mp (by omega)),
    show uniform.expect (estimate s x y) =
      uniform.expect (fun π ↦ sampleVariance s x π / s.card) +
      uniform.expect (fun π ↦ sampleVariance sᶜ y π / sᶜ.card) from
        uniform.expect_add (fun π ↦ sampleVariance s x π / s.card)
          (fun π ↦ sampleVariance sᶜ y π / sᶜ.card),
    Permutation.expect_div, Permutation.expect_div,
    sampleVariance_unbiased s hs, sampleVariance_unbiased _ hc]
  ring

theorem conservative (s : Finset I) (hs : 1 < s.card) (hc : 1 < sᶜ.card) (x y : I → ℝ) :
    uniform.expect (fun π ↦ error s x y π ^ 2) ≤ uniform.expect (estimate s x y) := by
  rw [← sub_nonneg, estimate_bias s hs hc]
  have hn : (1 : ℝ) < Fintype.card I := by exact_mod_cast lt_of_lt_of_le hs (card_le_univ s)
  exact div_nonneg (div_nonneg (sum_nonneg fun i _ ↦ mul_self_nonneg _)
    (sub_nonneg.mpr hn.le)) (Nat.cast_nonneg _)

/-- The estimator is unbiased precisely under constant individual treatment effects. -/
theorem unbiased_iff (s : Finset I) (hs : 1 < s.card) (hc : 1 < sᶜ.card) (x y : I → ℝ) :
    uniform.expect (estimate s x y) = uniform.expect (fun π ↦ error s x y π ^ 2) ↔
      ∃ δ : ℝ, ∀ i, x i - y i = δ := by
  have hn : (1 : ℝ) < Fintype.card I := by exact_mod_cast lt_of_lt_of_le hs (card_le_univ s)
  have h₀ : (Fintype.card I : ℝ) ≠ 0 := by linarith
  have h₁ : (Fintype.card I : ℝ) - 1 ≠ 0 := by linarith
  rw [← sub_eq_zero, estimate_bias s hs hc, popCov, div_eq_zero_iff, or_iff_left h₀,
    div_eq_zero_iff, or_iff_left h₁, sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg _)]
  constructor
  · intro h
    refine ⟨(∑ i, (x - y) i) / Fintype.card I, fun i ↦ ?_⟩
    exact sub_eq_zero.mp (mul_self_eq_zero.mp (h i (mem_univ _)))
  rintro ⟨δ, hδ⟩ i _
  simp [centered, Pi.sub_apply, hδ, mul_div_cancel_left₀ _ h₀]

end MathEconLib.CausalInference.Neyman
