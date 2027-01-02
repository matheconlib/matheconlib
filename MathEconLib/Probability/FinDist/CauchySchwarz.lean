/-
Copyright (c) 2026 Yuanhongde Wang, Sven Hardy Benson, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang, Sven Hardy Benson, Bo Cowgill
-/
module

public import MathEconLib.Probability.FinDist.SquaredDistance
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cauchy–Schwarz for finite probability laws

The pointwise majorant form can be applied twice for a two-stage draw. Equality for
the product bound requires one common slope on the support unless the first function
vanishes there. Based on Sven Hardy Benson's stationary response bound (#1322) and
Yuanhongde Wang's coarsening argument (#2014).
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist

variable {J : Type*} [Fintype J]

/-- Average a pointwise product bound under a finite law. -/
theorem expect_sq_le_expect_mul_expect (μ : FinDist J)
    (r f g : J → ℝ)
    (hf : ∀ s, 0 ≤ f s) (hg : ∀ s, 0 ≤ g s) (h : ∀ s, r s ^ 2 ≤ f s * g s) :
    μ.expect r ^ 2 ≤ μ.expect f * μ.expect g := by
  simp only [expect_eq_sum, smul_eq_mul]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun s _ ↦ mul_nonneg (μ.nonneg s) (hf s)) (fun s _ ↦ mul_nonneg (μ.nonneg s) (hg s))
  intro s _
  rw [mul_pow, mul_mul_mul_comm (μ.pmf s) (f s), ← sq]
  exact mul_le_mul_of_nonneg_left (h s) (sq_nonneg _)

variable (μ : FinDist J) (p y : J → ℝ)

/-- Weighted Cauchy–Schwarz for the cross moment. -/
theorem expect_mul_sq_le :
    (μ.expect (fun j ↦ p j * y j)) ^ 2 ≤
      μ.expect (fun j ↦ p j ^ 2) * μ.expect (fun j ↦ y j ^ 2) :=
  μ.expect_sq_le_expect_mul_expect _ _ _ (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
    (fun _ ↦ (mul_pow _ _ 2).le)

private noncomputable def cross : ℝ := μ.expect fun j ↦ p j * y j

private noncomputable def energy : ℝ := μ.expect fun j ↦ (p j) ^ 2

private theorem energy_zero_iff :
    energy μ p = 0 ↔ ∀ j, 0 < μ.pmf j → p j = 0 := by
  simpa only [energy, sub_zero, Real.norm_eq_abs, sq_abs, support, Finset.mem_filter,
    Finset.mem_univ, true_and] using μ.expect_norm_sub_sq_eq_zero_iff p (fun _ ↦ 0)

private theorem complete_square (t : ℝ) :
    energy μ p * energy μ (fun j ↦ y j - t * p j) =
      energy μ p * energy μ y - (cross μ p y) ^ 2 + (t * energy μ p - cross μ p y) ^ 2 := by
  have h : energy μ (fun j ↦ y j - t * p j) =
      energy μ y - (2 * t) * cross μ p y + t ^ 2 * energy μ p := by
    simp only [energy, cross, FinDist.expect_eq_sum, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h]
  ring

private theorem complete_square_min (h : energy μ p ≠ 0) :
    energy μ p * energy μ (fun j ↦ y j - cross μ p y / energy μ p * p j) =
      energy μ p * energy μ y - (cross μ p y) ^ 2 := by
  rw [complete_square, div_mul_cancel₀ _ h, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero]

/-- Equality in the weighted Cauchy bound includes the zero first vector. Otherwise
the same slope must work at all positive-mass outcomes, not one slope per cell. -/
theorem expect_mul_sq_eq_iff :
    (μ.expect (fun j ↦ p j * y j)) ^ 2 =
      μ.expect (fun j ↦ p j ^ 2) * μ.expect (fun j ↦ y j ^ 2) ↔
      (∀ j, 0 < μ.pmf j → p j = 0) ∨
      ∃ t : ℝ, ∀ j, 0 < μ.pmf j → y j = t * p j := by
  change (cross μ p y) ^ 2 = energy μ p * energy μ y ↔ _
  rw [← energy_zero_iff]
  constructor
  · intro h
    by_cases h0 : energy μ p = 0
    · exact Or.inl h0
    · right
      refine ⟨cross μ p y / energy μ p, ?_⟩
      have eq := complete_square_min μ p y h0
      rw [← h, sub_self] at eq
      have hz := (mul_eq_zero.mp eq).resolve_left h0
      exact fun j hj ↦ sub_eq_zero.mp ((energy_zero_iff μ _).mp hz j hj)
  · rintro (h | ⟨t, ht⟩)
    · have hb : (cross μ p y) ^ 2 ≤ energy μ p * energy μ y := expect_mul_sq_le μ p y
      rw [h, zero_mul] at hb ⊢
      exact le_antisymm hb (sq_nonneg _)
    · have hz : energy μ (fun j ↦ y j - t * p j) = 0 :=
        (energy_zero_iff μ _).mpr fun j hj ↦ sub_eq_zero.mpr (ht j hj)
      have eq := complete_square μ p y t
      rw [hz, mul_zero] at eq
      have hb : (cross μ p y) ^ 2 ≤ energy μ p * energy μ y := expect_mul_sq_le μ p y
      apply le_antisymm hb
      linarith only [eq, sq_nonneg (t * energy μ p - cross μ p y)]

end MathEconLib.Probability.FinDist
