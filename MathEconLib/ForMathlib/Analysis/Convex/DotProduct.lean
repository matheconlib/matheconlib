/-
Copyright (c) 2026 Bo Cowgill, Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill, Tetsuya Kaji
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Algebra.Order.Pi
import Mathlib.Analysis.Convex.Basic

/-!
# Dot products on finite boxes

When the coordinates vary freely between their bounds, the signs of the weights
determine which two corners minimize and maximize the dot product. Convexity gives
every intermediate value. Equal bounds fix a coordinate at their common value.

The proof of `image_dotProduct_Icc_of_le` is adapted from Tetsuya Kaji's
[Lean proof](https://github.com/matheconlib/matheconlib/pull/2155#issuecomment-8295017878).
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

/-- The image of a box under a dot product is the interval obtained by summing the
smaller and the larger weighted endpoints of each coordinate, respectively. -/
theorem image_dotProduct_Icc_of_le {ι : Type*} [Fintype ι] (w l u : ι → ℝ) (h : l ≤ u) :
    (fun e : ι → ℝ ↦ w ⬝ᵥ e) '' Icc l u =
      Icc (∑ i, min (w i * l i) (w i * u i)) (∑ i, max (w i * l i) (w i * u i)) := by
  let r : ι → ℝ := fun i ↦ (u i - l i) / 2
  let m := l + r
  have hr : 0 ≤ r := fun i ↦ div_nonneg (sub_nonneg.mpr (h i)) zero_le_two
  have hl : m + -r = l := add_neg_cancel_right l r
  have hu : m + r = u := by
    ext i
    simp [m, r, add_assoc]
  have hbox : Icc l u = (fun e ↦ m + e) '' Icc (-r) r := by
    rw [image_const_add_Icc, hl, hu]
  have hc : (fun e : ι → ℝ ↦ w ⬝ᵥ e) ∘ (fun e ↦ m + e) =
      (fun x ↦ w ⬝ᵥ m + x) ∘ (w ⬝ᵥ ·) := funext (dotProduct_add w m)
  rw [hbox, ← image_comp, hc, image_comp, image_dotProduct_Icc w r hr, image_const_add_Icc]
  have hmin (x : ℝ) : min (-x) x = -|x| := by
    simpa only [neg_neg, abs_eq_max_neg] using min_neg_neg x (-x)
  have hmax (x : ℝ) : max (-x) x = |x| := by rw [max_comm, abs_eq_max_neg]
  have habs (i : ι) : |w i * r i| = |w i| * r i := by rw [abs_mul, abs_of_nonneg (hr i)]
  rw [← hl, ← hu]
  simp only [Pi.add_apply, Pi.neg_apply, mul_add, mul_neg, min_add_add_left, max_add_add_left,
    hmin, hmax, habs, Finset.sum_add_distrib, Finset.sum_neg_distrib, dotProduct]
