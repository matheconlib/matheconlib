/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Macroeconomics.LeontiefProductivity

/-!
# Resource savings from a change of technique

A is the original intermediate input matrix and T the replacement.
With fixed final demand, evaluate reductions in input coefficients at
the new gross output, then propagate them through the original economy.
B records primary resource use per unit of gross output.
-/

@[expose] public section

namespace MathEconLibExamples.Leontief

open Matrix

variable {I R : Type*} [Fintype I] {A T : Matrix I I ℝ} {B : Matrix R I ℝ}
  {d : I → ℝ}

/-- A reduction in intermediate requirements preserves the old surplus witness. -/
theorem productive_of_reduction (hp : Productive A) (h : ∀ i j, T i j ≤ A i j) :
    Productive T := by
  obtain ⟨w, hw, hs⟩ := hp
  refine ⟨w, hw, fun i ↦ lt_of_le_of_lt ?_ (hs i)⟩
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (h i j) (hw j).le

/-- Nonnegative resource intensities preserve nonnegative output. -/
theorem requirements_nonneg (hb : ∀ r i, 0 ≤ B r i) (hd : 0 ≤ d) :
    0 ≤ B *ᵥ d :=
  fun r ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hb r i) (hd i)

variable [DecidableEq I]

/-- Exact finite change of the Leontief inverse, including changes of mixed sign. -/
theorem inverse_change (ha : IsUnit (1 - A)) (ht : IsUnit (1 - T)) :
    (1 - A)⁻¹ - (1 - T)⁻¹ = (1 - A)⁻¹ * (A - T) * (1 - T)⁻¹ := by
  have he : A - T = (1 - T) - (1 - A) := (sub_sub_sub_cancel_left T A 1).symm
  rw [he, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp ht),
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp ha), Matrix.mul_one, Matrix.one_mul]

/-- Fixed final demand releases exactly the direct input savings and
their upstream requirements. -/
theorem output_savings (ha : IsUnit (1 - A)) (ht : IsUnit (1 - T)) (d : I → ℝ) :
    (1 - A)⁻¹ *ᵥ d - (1 - T)⁻¹ *ᵥ d =
      (1 - A)⁻¹ *ᵥ ((A - T) *ᵥ ((1 - T)⁻¹ *ᵥ d)) := by
  rw [← sub_mulVec, inverse_change ha ht, ← mulVec_mulVec, ← mulVec_mulVec]

/-- Exact savings in each primary resource at fixed direct intensities. -/
theorem resource_savings (ha : IsUnit (1 - A)) (ht : IsUnit (1 - T))
    (B : Matrix R I ℝ) (d : I → ℝ) :
    (B * (1 - A)⁻¹) *ᵥ d - (B * (1 - T)⁻¹) *ᵥ d =
      (B * (1 - A)⁻¹) *ᵥ ((A - T) *ᵥ ((1 - T)⁻¹ *ᵥ d)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec d B (1 - T)⁻¹, ← mulVec_sub,
    output_savings ha ht, ← mulVec_mulVec _ B (1 - A)⁻¹]

/-- If direct primary requirements also change, add their effect at the
new production scale. This identity allows a rise in some intensities. -/
theorem joint_savings (ha : IsUnit (1 - A)) (ht : IsUnit (1 - T))
    (B C : Matrix R I ℝ) (d : I → ℝ) :
    (B * (1 - A)⁻¹) *ᵥ d - (C * (1 - T)⁻¹) *ᵥ d =
      (B * (1 - A)⁻¹) *ᵥ ((A - T) *ᵥ ((1 - T)⁻¹ *ᵥ d)) +
        (B - C) *ᵥ ((1 - T)⁻¹ *ᵥ d) := by
  rw [← resource_savings ha ht, sub_mulVec, mulVec_mulVec, mulVec_mulVec,
    sub_add_sub_cancel]

/-- All primary requirements weakly fall when the intermediate coefficients fall. -/
theorem resource_mono (ht : ∀ i j, 0 ≤ T i j) (h : ∀ i j, T i j ≤ A i j)
    (hp : Productive A) (hb : ∀ r i, 0 ≤ B r i) (hd : 0 ≤ d) :
    (B * (1 - T)⁻¹) *ᵥ d ≤ (B * (1 - A)⁻¹) *ᵥ d := by
  have hu := (inverse_iff (A := A) (fun i j ↦ (ht i j).trans (h i j))).mp hp
  have hv := (inverse_iff ht).mp (productive_of_reduction hp h)
  rw [← sub_nonneg, resource_savings hu.1 hv.1, ← mulVec_mulVec]
  exact requirements_nonneg hb (requirements_nonneg hu.2
    (requirements_nonneg (B := A - T) (fun i j ↦ sub_nonneg.mpr (h i j))
      (requirements_nonneg hv.2 hd)))

/-- Every individual direct and indirect input multiplier weakly falls. -/
theorem inverse_mono (ht : ∀ i j, 0 ≤ T i j) (h : ∀ i j, T i j ≤ A i j)
    (hp : Productive A) (i j : I) : (1 - T)⁻¹ i j ≤ (1 - A)⁻¹ i j := by
  have h₁ : ∀ i j, 0 ≤ (1 : Matrix I I ℝ) i j := by
    intro k l
    rw [Matrix.one_apply]
    split <;> simp
  have hd : (0 : I → ℝ) ≤ Pi.single j 1 := by
    intro k
    simp [Pi.single_apply]
    split <;> simp
  have hm := resource_mono ht h hp h₁ hd
  rw [Matrix.one_mul, Matrix.one_mul, mulVec_single_one, mulVec_single_one] at hm
  exact hm i

end MathEconLibExamples.Leontief
