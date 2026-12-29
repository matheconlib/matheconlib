/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.Regression
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-!
# Attainment of the weighted fixed-effects regression

A square-root-weight embedding reduces least squares to nearest-point projection
onto a finite-dimensional linear subspace. Individual observation weights may vanish.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.SyntheticDiD

open MathEconLib.Probability
open scoped BigOperators

private theorem exists_leastSquares {P J : Type*} [AddCommGroup P] [Module ℝ P]
    [Fintype J] (L : P →ₗ[ℝ] EuclideanSpace ℝ J) (y : EuclideanSpace ℝ J) :
    ∃ p, ∀ q, ‖y - L p‖ ^ 2 ≤ ‖y - L q‖ ^ 2 := by
  obtain ⟨z, hz, he⟩ := L.range.exists_norm_eq_iInf_of_complete_subspace
    L.range.isClosed_of_finiteDimensional.isComplete y
  obtain ⟨p, rfl⟩ := hz
  refine ⟨p, fun q ↦ ?_⟩
  have hn : ‖y - L p‖ ≤ ‖y - L q‖ := by
    rw [he]
    have hb : BddBelow (Set.range (fun w : L.range ↦ ‖y - (w : EuclideanSpace ℝ J)‖)) := by
      refine ⟨0, ?_⟩
      rintro r ⟨w, rfl⟩
      exact norm_nonneg _
    exact ciInf_le hb ⟨L q, LinearMap.mem_range_self L q⟩
  exact pow_le_pow_left₀ (norm_nonneg _) hn 2

variable {C I B A : Type*} [Fintype C] [Fintype I] [Fintype B] [Fintype A]

private noncomputable def weightMap (ω : FinDist C) (ν : FinDist I)
    (l : FinDist B) (π : FinDist A) :
    Panel C I B A →ₗ[ℝ] EuclideanSpace ℝ ((C ⊕ I) × (B ⊕ A)) where
  toFun Y := WithLp.toLp 2 (fun it ↦
    Real.sqrt (Sum.elim ω.pmf ν.pmf it.1 * Sum.elim l.pmf π.pmf it.2) * Y it.1 it.2)
  map_add' Y Z := by ext it; simp [mul_add]
  map_smul' s Y := by ext it; simp [mul_left_comm]

private noncomputable def fittedMap :
    ((C ⊕ I → ℝ) × (B ⊕ A → ℝ) × ℝ) →ₗ[ℝ] Panel C I B A where
  toFun p := additive p.1 p.2.1 + treatment (fun _ _ ↦ p.2.2)
  map_add' p q := by
    funext i t
    cases i <;> cases t <;> simp [additive, treatment] <;> ring
  map_smul' s p := by
    funext i t
    cases i <;> cases t <;> simp [additive, treatment] <;> ring

private lemma weightMap_norm (ω : FinDist C) (ν : FinDist I)
    (l : FinDist B) (π : FinDist A) (R : Panel C I B A) :
    ‖weightMap ω ν l π R‖ ^ 2 =
      blockLoss ω l (fun c b ↦ R (.inl c) (.inl b)) +
      blockLoss ω π (fun c a ↦ R (.inl c) (.inr a)) +
      blockLoss ν l (fun i b ↦ R (.inr i) (.inl b)) +
      blockLoss ν π (fun i a ↦ R (.inr i) (.inr a)) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [weightMap, LinearMap.coe_mk, AddHom.coe_mk,
    Fintype.sum_prod_type, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    mul_pow]
  simp_rw [Real.sq_sqrt (mul_nonneg (ω.nonneg _) (l.nonneg _)),
    Real.sq_sqrt (mul_nonneg (ω.nonneg _) (π.nonneg _)),
    Real.sq_sqrt (mul_nonneg (ν.nonneg _) (l.nonneg _)),
    Real.sq_sqrt (mul_nonneg (ν.nonneg _) (π.nonneg _))]
  simp [blockLoss, FinDist.expect, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  ring

/-- The finite weighted regression always has a global minimizer, including when
some probability weights are zero. -/
theorem exists_regressionMinimizer (ω : FinDist C) (ν : FinDist I)
    (l : FinDist B) (π : FinDist A) (Y : Panel C I B A) :
    ∃ u v β, IsRegressionMinimizer ω ν l π Y u v β := by
  let W := weightMap ω ν l π
  obtain ⟨p, hp⟩ := exists_leastSquares (W.comp fittedMap) (W Y)
  refine ⟨p.1, p.2.1, p.2.2, fun u v β ↦ ?_⟩
  have h := hp (u, v, β)
  simp only [LinearMap.comp_apply, ← map_sub] at h
  simpa only [W, fittedMap, LinearMap.coe_mk, AddHom.coe_mk, regressionResidual,
    weightMap_norm, regressionLoss] using h

/-- The SDID contrast is attained as the coefficient of a global regression minimizer. -/
theorem exists_regressionMinimizer_at_contrast (ω : FinDist C) (ν : FinDist I)
    (l : FinDist B) (π : FinDist A) (Y : Panel C I B A) :
    ∃ u v, IsRegressionMinimizer ω ν l π Y u v (contrast ω ν l π Y) := by
  obtain ⟨u, v, β, h⟩ := exists_regressionMinimizer ω ν l π Y
  have he := coefficient_eq_contrast ω ν l π Y u v β h
  exact ⟨u, v, he ▸ h⟩

end MathEconLib.Examples.Econometrics.SyntheticDiD
