/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Pi

import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Stiemke's theorem for a subspace

A real subspace in finitely many coordinates admits strictly positive annihilating weights
exactly when its only nonnegative vector is zero. For example, take a span of dated net
trades, including the initial expense as a negative entry. The weights value each trade at zero,
and the condition on the span rules out a gain in any one coordinate without a loss elsewhere.

## References

* E. Stiemke (1915), *Über positive Lösungen homogener linearer Gleichungen*,
  Mathematische Annalen **76**, 340–342. [DOI](https://doi.org/10.1007/BF01458147).
  Here the subspace takes the place of a matrix row span.
* For the one-period asset pricing application, compare Hans Föllmer and Alexander Schied
  (2004), [Stochastic Finance](https://doi.org/10.1515/9783110212075), 2nd ed., Theorem 1.6.
  Here positive state prices represent the cost map on finitely many states. No reference
  probability or traded bond is required.

## Provenance

Adapted from Raphael Coelho's `MathFin.exists_pos_dual_of_disjoint_stdSimplex` and
`MathFin.exists_pos_separating_of_cone_disjoint_simplex` in
[formal-mathfin](https://github.com/formal-applied-math/formal-mathfin/tree/d7c8deb458c919c6bb7320b59455c94caaecd115/MathFin/Pricing/Duality).
This version uses `ProperCone.hyperplane_separation` directly, represents the functional by
`dotProductEquiv` and proves the converse.
-/

public section

namespace Submodule

variable {ι : Type*} [Fintype ι]

/-- **Stiemke's theorem.** A subspace admits a vector of strictly positive weights
annihilating it iff it contains no nonzero nonnegative vector. -/
theorem exists_pos_dotProduct_eq_zero_iff (S : Submodule ℝ (ι → ℝ)) :
    (∃ q : ι → ℝ, (∀ i, 0 < q i) ∧ ∀ x ∈ S, q ⬝ᵥ x = 0) ↔
      ∀ x ∈ S, 0 ≤ x → x = 0 := by
  classical
  constructor
  · rintro ⟨q, hq, hS⟩ x hx hx₀
    have hzero : (fun i ↦ q i * x i) = 0 :=
      (Fintype.sum_eq_zero_iff_of_nonneg fun i ↦ mul_nonneg (hq i).le (hx₀ i)).mp (hS x hx)
    exact funext fun i ↦ (mul_eq_zero.mp (congrFun hzero i)).resolve_left (hq i).ne'
  intro hS
  -- The simplex contains only nonzero nonnegative vectors.
  let K : Set (ι → ℝ) := Set.range fun w : Convexity.StdSimplex ℝ ι ↦ ⇑w.weights
  have hconv : Convex ℝ K := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ a b ha hb hab
    exact ⟨Convexity.convexCombPair a b ha hb hab u v, by simp⟩
  have hcomp : IsCompact K :=
    isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous
  let C : ProperCone ℝ (ι → ℝ) :=
    ⟨S.restrictScalars (Nonneg ℝ), S.isClosed_of_finiteDimensional⟩
  have hd : Disjoint K C := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨w, rfl⟩ hw
    have hw₀ := hS w.weights hw w.weights_nonneg
    have hone := w.total_of_fintype
    rw [hw₀] at hone
    simp at hone
  obtain ⟨f, hf, hK⟩ := C.hyperplane_separation hconv hcomp hd
  obtain ⟨q, hq⟩ := (dotProductEquiv ℝ ι).surjective (-f.toLinearMap)
  have hval (x : ι → ℝ) : q ⬝ᵥ x = -f x := DFunLike.congr_fun hq x
  refine ⟨q, fun i ↦ ?_, fun x hx ↦ ?_⟩
  · have hi : Pi.single i (1 : ℝ) ∈ K :=
      ⟨.single i, by simp [Finsupp.single_eq_pi_single]⟩
    rw [← dotProduct_single_one q i, hval]
    exact neg_pos.mpr (hK _ hi)
  · -- Both signs of a vector in the subspace lie in the cone.
    rw [hval, neg_eq_zero]
    have hneg := hf (-x) (S.neg_mem hx)
    rw [map_neg, neg_nonneg] at hneg
    exact le_antisymm hneg (hf _ hx)

end Submodule

/-- **First fundamental theorem of asset pricing, in linear form.**
A linear form `c` on an arbitrary real vector space
factors through a finite vector of linear measurements `D` with strictly positive coefficients
iff a nonpositive value of `c` and nonnegative measurements force both to vanish.

In a one-period market `c` is cost and `D` is delivery. The extra coordinate in the proof
records the initial receipt, so a strictly negative cost with zero delivery is excluded too. -/
theorem LinearMap.exists_pos_dotProduct_comp_iff {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype ι] (c : E →ₗ[ℝ] ℝ) (D : E →ₗ[ℝ] (ι → ℝ)) :
    (∃ q : ι → ℝ, (∀ i, 0 < q i) ∧ ∀ x, c x = q ⬝ᵥ D x) ↔
      ∀ x, c x ≤ 0 → 0 ≤ D x → c x = 0 ∧ D x = 0 := by
  let G : E →ₗ[ℝ] (Option ι → ℝ) :=
    LinearMap.pi fun i ↦ i.elim (-c) fun j ↦ (LinearMap.proj j).comp D
  have hnone (x : E) : G x none = -c x := rfl
  have hsome (x : E) (i : ι) : G x (some i) = D x i := rfl
  have hdot (w : Option ι → ℝ) (x : E) :
      w ⬝ᵥ G x = -(w none * c x) + (fun i ↦ w (some i)) ⬝ᵥ D x := by
    simp only [dotProduct, Fintype.sum_option, hnone, hsome, mul_neg]
  constructor
  · rintro ⟨q, hq, hprice⟩ x hc hD
    let w : Option ι → ℝ := fun i ↦ i.elim 1 q
    have hw : ∀ i, 0 < w i
      | none => one_pos
      | some i => hq i
    have hG : ∀ y ∈ LinearMap.range G, w ⬝ᵥ y = 0 := by
      rintro _ ⟨y, rfl⟩
      rw [hdot]
      change -(1 * c y) + q ⬝ᵥ D y = 0
      rw [one_mul, hprice, neg_add_cancel]
    have hpos : 0 ≤ G x := by
      rintro (_ | i)
      · exact neg_nonneg.mpr hc
      · exact hD i
    have hx := (LinearMap.range G).exists_pos_dotProduct_eq_zero_iff.mp
      ⟨w, hw, hG⟩ _ ⟨x, rfl⟩ hpos
    exact ⟨neg_eq_zero.mp (congrFun hx none), funext fun i ↦ congrFun hx (some i)⟩
  · intro h
    have hG : ∀ y ∈ LinearMap.range G, 0 ≤ y → y = 0 := by
      rintro _ ⟨x, rfl⟩ hx
      obtain ⟨hc, hD⟩ := h x (neg_nonneg.mp (hx none)) (fun i ↦ hx (some i))
      funext i
      cases i <;> simp [hnone, hsome, hc, hD]
    obtain ⟨w, hw, hwG⟩ := (LinearMap.range G).exists_pos_dotProduct_eq_zero_iff.mpr hG
    -- Normalize at the distinguished coordinate. No measurement needs to be constant.
    refine ⟨(w none)⁻¹ • fun i ↦ w (some i), fun i ↦ mul_pos (inv_pos.mpr (hw none)) (hw _), ?_⟩
    intro x
    have hx := hwG (G x) ⟨x, rfl⟩
    rw [hdot, neg_add_eq_zero] at hx
    rw [smul_dotProduct, smul_eq_mul, ← hx, inv_mul_cancel_left₀ (hw none).ne']
