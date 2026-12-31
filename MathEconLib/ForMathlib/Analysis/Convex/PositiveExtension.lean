/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.ForMathlib.Analysis.Convex.Stiemke

import MathEconLib.ForMathlib.WeightedSum
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Order.Pi
import Mathlib.LinearAlgebra.Prod

/-!
# Extending a positive linear valuation by one coordinate

For a vector outside a given range, strict inequalities against every upper and lower cover
are jointly sufficient for a strictly positive extension. Neither a bounding vector nor an
optimizer is assumed. The supremum of strictly positive valuations is the infimum of
upper covering costs, and their infimum is the supremum of lower covering costs.

## References

* Hans Föllmer and Alexander Schied (2004), [Stochastic Finance](https://doi.org/10.1515/9783110212075),
  2nd ed., Theorems 1.30 and 1.31 on admissible prices and hedging bounds, and
  Corollary 1.34(b) on the open price interval. Here the state set is finite, claims may be
  signed and constant delivery need not be attainable. The bounds are stated without
  asserting that an optimal hedge exists.
* Compare Raphael Coelho's
  [grid superhedging result](https://github.com/formal-applied-math/formal-mathfin/blob/d7c8deb458c919c6bb7320b59455c94caaecd115/MathFin/Risk/SuperhedgingOnGrid.lean#L86).
  The proof here uses extension by one coordinate and requires no reference law.
-/

public section

namespace LinearMap

open scoped Pointwise

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]

private theorem strictMono_dotProduct_of_pos {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    StrictMono (dotProduct q) := by
  intro u v huv
  obtain ⟨hle, i, hi⟩ := Pi.lt_def.mp huv
  have h := (Finset.sum_smul_lt_sum_smul_iff_of_le_on_pos (f := u) (g := v) Finset.univ q
    (fun j _ ↦ (hq j).le) (fun j _ _ ↦ hle j)).mpr ⟨i, Finset.mem_univ i, hq i, hi⟩
  simpa only [dotProduct, smul_eq_mul] using h

/-- A value `r` for a vector `y` outside the range of `D` is consistent with strictly
positive weights iff it lies strictly above the cost of each lower cover and strictly below
the cost of each upper cover. The existing system must itself admit positive weights. -/
theorem exists_pos_dotProduct_eq_iff_of_notMem_range (c : E →ₗ[ℝ] ℝ) (D : E →ₗ[ℝ] (ι → ℝ))
    (h : ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ ∀ x, c x = p ⬝ᵥ D x)
    {y : ι → ℝ} (hy : y ∉ range D) (r : ℝ) :
    (∃ q : ι → ℝ, (∀ i, 0 < q i) ∧ (∀ x, c x = q ⬝ᵥ D x) ∧ q ⬝ᵥ y = r) ↔
      (∀ x, D x ≤ y → c x < r) ∧ (∀ x, y ≤ D x → r < c x) := by
  constructor
  · rintro ⟨q, hq, hprice, rfl⟩
    have hm := strictMono_dotProduct_of_pos hq
    have hne (x : E) : D x ≠ y := fun he ↦ hy ⟨x, he⟩
    constructor
    · intro x hx
      rw [hprice]
      exact hm (hx.lt_of_ne (hne x))
    · intro x hx
      rw [hprice]
      exact hm (hx.lt_of_ne (hne x).symm)
  rintro ⟨hl, hu⟩
  -- Add one real coordinate for the position in the extra vector.
  let C := c.coprod (toSpanSingleton ℝ ℝ r)
  let F := D.coprod (toSpanSingleton ℝ (ι → ℝ) y)
  have hCF : ∀ z, C z ≤ 0 → 0 ≤ F z → C z = 0 ∧ F z = 0 := by
    rintro ⟨x, t⟩ hc hD
    change c x + t • r ≤ 0 at hc
    change 0 ≤ D x + t • y at hD
    have hv : -D x ≤ t • y := by simpa using add_le_add (le_refl (-D x)) hD
    have hw : t • r ≤ -c x := by simpa using add_le_add (le_refl (-c x)) hc
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · -- A short position would give an upper cover costing at most r.
      have hcover : y ≤ D (t⁻¹ • -x) := by
        rw [map_smul, map_neg, smul_inv_le_iff_of_neg ht]
        exact hv
      have hh := hu _ hcover
      rw [map_smul, map_neg, smul_inv_lt_iff_of_neg ht] at hh
      exact (hw.not_gt hh).elim
    · simp only [zero_smul, add_zero] at hc hD
      simpa [C, F] using (c.exists_pos_dotProduct_comp_iff D).mp h x hc hD
    · -- A long position would give a lower cover costing at least r.
      have hcover : D (t⁻¹ • -x) ≤ y := by
        rw [map_smul, map_neg, inv_smul_le_iff_of_pos ht]
        exact hv
      have hh := hl _ hcover
      rw [map_smul, map_neg, inv_smul_lt_iff_of_pos ht] at hh
      exact (hw.not_gt hh).elim
  obtain ⟨q, hq, hqF⟩ := (C.exists_pos_dotProduct_comp_iff F).mpr hCF
  exact ⟨q, hq, fun x ↦ by simpa [C, F] using hqF (x, 0),
    by simpa [C, F] using (hqF (0, 1)).symm⟩

/-- **Upper valuation by covers.** If the existing market admits a strictly positive valuation,
the least upper bound of all strictly positive valuations of `y` is the greatest lower bound
of the costs of vectors dominating `y`. The equivalence also covers the unbounded case,
when neither side holds at any real number. -/
theorem isLUB_pos_dotProduct_iff_isGLB (c : E →ₗ[ℝ] ℝ) (D : E →ₗ[ℝ] (ι → ℝ))
    (h : ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ ∀ x, c x = p ⬝ᵥ D x) (y : ι → ℝ) (b : ℝ) :
    IsLUB {r | ∃ q : ι → ℝ, (∀ i, 0 < q i) ∧ (∀ x, c x = q ⬝ᵥ D x) ∧ q ⬝ᵥ y = r} b ↔
      IsGLB {r | ∃ x, y ≤ D x ∧ c x = r} b := by
  let P := {r | ∃ q : ι → ℝ, (∀ i, 0 < q i) ∧ (∀ x, c x = q ⬝ᵥ D x) ∧ q ⬝ᵥ y = r}
  let U := {r | ∃ x, y ≤ D x ∧ c x = r}
  have weak : ∀ p ∈ P, ∀ u ∈ U, p ≤ u := by
    rintro _ ⟨q, hq, hqD, rfl⟩ _ ⟨x, hx, rfl⟩
    rw [hqD]
    exact dotProduct_le_dotProduct_of_nonneg_left hx (fun i ↦ (hq i).le)
  -- A strict gap would allow a consistent value above an upper bound.
  have noGap {p u : ℝ} (hp : p ∈ upperBounds P) (hu : u ∈ lowerBounds U) : u ≤ p := by
    obtain ⟨q, hq, hqD⟩ := h
    have hqy : q ⬝ᵥ y ≤ p := hp ⟨q, hq, hqD, rfl⟩
    by_cases hy : y ∈ range D
    · obtain ⟨x, rfl⟩ := hy
      exact le_trans (hu ⟨x, le_rfl, hqD x⟩) hqy
    by_contra! hlt
    obtain ⟨r, hpr, hru⟩ := exists_between hlt
    refine hpr.not_ge (hp ((c.exists_pos_dotProduct_eq_iff_of_notMem_range D
      ⟨q, hq, hqD⟩ hy r).mpr ⟨?_, ?_⟩))
    · intro x hx
      rw [hqD]
      exact lt_of_le_of_lt
        (dotProduct_le_dotProduct_of_nonneg_left hx (fun i ↦ (hq i).le)) (hqy.trans_lt hpr)
    · exact fun x hx ↦ hru.trans_le (hu ⟨x, hx, rfl⟩)
  constructor
  · rintro ⟨hb, hleast⟩
    exact ⟨fun u hu ↦ hleast (fun p hp ↦ weak p hp u hu), fun _ hl ↦ noGap hb hl⟩
  · rintro ⟨hb, hgreatest⟩
    exact ⟨fun p hp ↦ hgreatest (weak p hp), fun _ hu ↦ noGap hu hb⟩

/-- **Lower valuation by covers.** If the existing market admits a strictly positive valuation,
the greatest lower bound of all strictly positive valuations of `y` is the least upper bound
of the costs of vectors dominated by `y`. Apply upper valuation by covers to `-y`. -/
theorem isGLB_pos_dotProduct_iff_isLUB (c : E →ₗ[ℝ] ℝ) (D : E →ₗ[ℝ] (ι → ℝ))
    (h : ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ ∀ x, c x = p ⬝ᵥ D x) (y : ι → ℝ) (b : ℝ) :
    IsGLB {r | ∃ q : ι → ℝ, (∀ i, 0 < q i) ∧ (∀ x, c x = q ⬝ᵥ D x) ∧ q ⬝ᵥ y = r} b ↔
      IsLUB {r | ∃ x, D x ≤ y ∧ c x = r} b := by
  have hprice :
      {r | ∃ q : ι → ℝ, (∀ i, 0 < q i) ∧ (∀ x, c x = q ⬝ᵥ D x) ∧ q ⬝ᵥ (-y) = r} =
        -{r | ∃ q : ι → ℝ, (∀ i, 0 < q i) ∧ (∀ x, c x = q ⬝ᵥ D x) ∧ q ⬝ᵥ y = r} := by
    ext r
    simp only [Set.mem_neg, Set.mem_ofPred_eq, dotProduct_neg, neg_eq_iff_eq_neg]
  have hcover : {r | ∃ x, -y ≤ D x ∧ c x = r} = -{r | ∃ x, D x ≤ y ∧ c x = r} := by
    ext r
    simp only [Set.mem_neg, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-x, by simpa only [map_neg, neg_neg] using neg_le_neg hx, map_neg _ _⟩
    · rintro ⟨x, hx, hr⟩
      exact ⟨-x, by simpa only [map_neg] using neg_le_neg hx, by rw [map_neg, hr, neg_neg]⟩
  simpa only [hprice, hcover, isLUB_neg', isGLB_neg'] using
    c.isLUB_pos_dotProduct_iff_isGLB D h (-y) (-b)

end LinearMap
