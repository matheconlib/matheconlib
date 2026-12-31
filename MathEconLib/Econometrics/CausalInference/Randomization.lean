/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Complete randomization and finite randomization inference

Uniformly permute units into fixed treatment and control slots. For a sharp null,
rank the observed statistic against its randomization distribution, including ties.
-/

@[expose] public noncomputable section

namespace MathEconLib.CausalInference.Randomization

open MathEconLib.Probability Finset

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- The mean response of units permuted into the slots in s. -/
def arm (s : Finset I) (y : I → ℝ) (π : Equiv.Perm I) : ℝ :=
  (∑ i ∈ s, y (π i)) / s.card

private theorem slot (y : I → ℝ) (i : I) :
    FinDist.uniform.expect (fun π : Equiv.Perm I ↦ y (π i)) =
      (∑ j, y j) / Fintype.card I := by
  let a (j : I) := FinDist.uniform.expect (fun π : Equiv.Perm I ↦ y (π j))
  have he (j : I) : a j = a i := by
    simp only [a, FinDist.expect_uniform, Fintype.expect_eq_sum_div_card]
    simpa [Equiv.Perm.mul_apply] using congrArg (fun r : ℝ ↦ r / Fintype.card (Equiv.Perm I))
      (Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) fun π : Equiv.Perm I ↦ y (π i))
  have ht : ∑ j, a j = ∑ j, y j := by
    simp only [a, FinDist.expect, smul_eq_mul]
    rw [sum_comm]
    simp only [← mul_sum, Equiv.sum_comp]
    exact FinDist.uniform.expect_const (α := Equiv.Perm I) (∑ j, y j)
  simp_rw [he] at ht
  rw [sum_const, card_univ, nsmul_eq_mul] at ht
  exact (eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).mpr
    ((mul_comm _ _).trans ht)

theorem arm_unbiased (s : Finset I) (hs : s.Nonempty) (y : I → ℝ) :
    FinDist.uniform.expect (arm s y) = (∑ i, y i) / Fintype.card I := by
  have h : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  simp only [FinDist.expect, smul_eq_mul, arm, ← mul_div_assoc, ← sum_div, mul_sum]
  rw [sum_comm]
  have he (i : I) : (∑ π : Equiv.Perm I, FinDist.uniform.pmf π * y (π i)) =
      (∑ j, y j) / Fintype.card I := slot y i
  simp_rw [he]
  rw [sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ h]

theorem unbiased (s : Finset I) (hs : s.Nonempty) (hc : sᶜ.Nonempty) (y₁ y₀ : I → ℝ) :
    FinDist.uniform.expect (fun π ↦ arm s y₁ π - arm sᶜ y₀ π) =
      (∑ i, (y₁ i - y₀ i)) / Fintype.card I := by
  rw [FinDist.expect_sub, arm_unbiased s hs, arm_unbiased _ hc, sum_sub_distrib, sub_div]

variable {A : Type*} [Fintype A] (p : FinDist A)

/-- Upper tail with all ties included. -/
def tail (t : A → ℝ) (a : A) : ℝ := ∑ b with t a ≤ t b, p b

theorem size (t : A → ℝ) (α : ℝ) (hα : 0 ≤ α) :
    (∑ a with tail p t a ≤ α, p a) ≤ α := by
  let s := univ.filter fun a ↦ tail p t a ≤ α
  by_cases hs : s.Nonempty
  · obtain ⟨a, ha, hmin⟩ := exists_min_image s t hs
    refine le_trans ?_ (mem_filter.mp ha).2
    exact sum_le_sum_of_subset_of_nonneg
      (fun b hb ↦ mem_filter.mpr ⟨mem_univ _, hmin b hb⟩) (fun b _ _ ↦ p.nonneg b)
  change ∑ a ∈ s, p a ≤ α
  simpa [not_nonempty_iff_eq_empty.mp hs] using hα

/-- Control outcomes imputed under a candidate common additive effect. -/
def impute {U : Type*} (z : A → U → ℝ) (y : A → U → ℝ) (a : A) (δ : ℝ) (i : U) :=
  y a i - δ * z a i

/-- Confidence set by inversion. The statistic receives the imputed baseline and assignment. -/
def confidenceSet {U : Type*} (z y : A → U → ℝ) (stat : (U → ℝ) → A → ℝ)
    (α : ℝ) (a : A) : Set ℝ := {δ | α < tail p (stat (impute z y a δ)) a}

theorem noncoverage {U : Type*} (z y : A → U → ℝ) (stat : (U → ℝ) → A → ℝ)
    (α : ℝ) (hα : 0 ≤ α) (δ : ℝ) (base : U → ℝ)
    (sharp : ∀ a i, y a i = base i + δ * z a i) :
    (∑ a with tail p (stat (impute z y a δ)) a ≤ α, p a) ≤ α := by
  have he (a : A) : impute z y a δ = base := by
    funext i
    simp [impute, sharp]
  simp_rw [he]
  exact size p _ α hα

open scoped Classical in
theorem inversion {U : Type*} (z y : A → U → ℝ) (stat : (U → ℝ) → A → ℝ)
    (α : ℝ) (hα : 0 ≤ α) (δ : ℝ) (base : U → ℝ)
    (sharp : ∀ a i, y a i = base i + δ * z a i) :
    (∑ a with δ ∉ confidenceSet p z y stat α a, p a) ≤ α := by
  simpa [confidenceSet] using noncoverage p z y stat α hα δ base sharp

end MathEconLib.CausalInference.Randomization
