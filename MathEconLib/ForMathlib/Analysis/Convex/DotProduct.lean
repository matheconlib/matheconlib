/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Pi
import Mathlib.Analysis.Convex.Basic

/-!
# Dot products on symmetric boxes

When each coordinate varies independently between its two bounds, a signed corner
maximizes the dot product. The opposite corner minimizes it, and convexity gives
every intermediate value. A zero radius fixes the corresponding coordinate at zero.
-/

public section

open Set

/-- The image of a symmetric box under a dot product is the closed interval with
radius equal to the sum of the coordinate radii weighted by the absolute coefficients. -/
theorem image_dotProduct_Icc {ι : Type*} [Fintype ι] (w r : ι → ℝ) (hr : 0 ≤ r) :
    (fun e : ι → ℝ ↦ w ⬝ᵥ e) '' Icc (-r) r =
      Icc (-(∑ i, |w i| * r i)) (∑ i, |w i| * r i) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨e, he, rfl⟩
    apply abs_le.mp
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨he.1 i, he.2 i⟩) (abs_nonneg _)
  · let c : ι → ℝ := fun i ↦ if 0 ≤ w i then r i else -r i
    have hc : c ∈ Icc (-r) r := by
      have h (i : ι) : |c i| ≤ r i := by
        unfold c
        split <;> simp [abs_of_nonneg (hr i)]
      exact ⟨fun i ↦ (abs_le.mp (h i)).1, fun i ↦ (abs_le.mp (h i)).2⟩
    have hw : w ⬝ᵥ c = ∑ i, |w i| * r i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : 0 ≤ w i
      · simp [c, hi, abs_of_nonneg hi]
      · simp [c, hi, abs_of_neg (not_le.mp hi)]
    let L : (ι → ℝ) →ₗ[ℝ] ℝ := ⟨⟨dotProduct w, dotProduct_add w⟩, fun t ↦ dotProduct_smul t w⟩
    have hneg : -c ∈ Icc (-r) r := ⟨neg_le_neg hc.2, by simpa using neg_le_neg hc.1⟩
    refine ((convex_Icc (-r) r).linear_image L).ordConnected.out ?_ ⟨c, hc, hw⟩
    exact ⟨-c, hneg, (dotProduct_neg w c).trans (congrArg Neg.neg hw)⟩
