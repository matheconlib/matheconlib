/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Analysis.Convex.Cone.Closure
public import Mathlib.Analysis.Convex.Cone.Dual
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Tactic.Linarith

/-!
# Normalized separation of joint commodity and money increments
-/

public section

namespace MathEconLib

open Set

/-- A continuous functional nonpositive on the prescribed increments can be normalized
to one at a numeraire precisely when the closed cone of increments excludes it. -/
theorem exists_normalized_support_iff_notMem_closedCone {E : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] (Δ : Set E) (u : E) :
    (∃ q : E →L[ℝ] ℝ, q u = 1 ∧ ∀ d ∈ Δ, q d ≤ 0) ↔
      u ∉ (PointedCone.hull ℝ Δ).closure := by
  constructor
  · rintro ⟨q, hu, hΔ⟩ hmem
    let H := (ProperCone.positive ℝ ℝ).comap (-q)
    have hcone : PointedCone.hull ℝ Δ ≤ H.toPointedCone :=
      Submodule.span_le.mpr fun d hd ↦ by
        change d ∈ H
        simpa [H, ProperCone.mem_comap] using hΔ d hd
    have huH : u ∈ H := closure_minimal hcone H.isClosed' hmem
    have hle : (1 : ℝ) ≤ 0 := by simpa [H, ProperCone.mem_comap, hu] using huH
    exact (not_le_of_gt zero_lt_one) hle
  · intro hout
    let C : ProperCone ℝ E := ⟨(PointedCone.hull ℝ Δ).closure, isClosed_closure⟩
    obtain ⟨f, hf, hu⟩ := C.hyperplane_separation_point (x₀ := u) hout
    refine ⟨(f u)⁻¹ • f, by simp [hu.ne], ?_⟩
    intro d hd
    have hdC : d ∈ C := subset_closure (PointedCone.subset_hull hd)
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hu.le) (hf d hdC)

/-- A continuous linear price covers every prescribed money increment exactly when the closed
convex cone of joint increments excludes one unit of money at zero commodity increment. -/
theorem exists_continuousLinearMap_majorant_iff_unit_notMem_closedCone {E : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] (R : Set (E × ℝ)) :
    (∃ p : E →L[ℝ] ℝ, ∀ q ∈ R, q.2 ≤ p q.1) ↔
      ((0, 1) : E × ℝ) ∉ (PointedCone.hull ℝ R).closure := by
  rw [← exists_normalized_support_iff_notMem_closedCone]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨ContinuousLinearMap.snd ℝ E ℝ - p.comp (ContinuousLinearMap.fst ℝ E ℝ), ?_, ?_⟩
    · simp
    · intro d hd
      exact sub_nonpos.mpr (hp d hd)
  · rintro ⟨f, hf, hR⟩
    refine ⟨-(f.comp (ContinuousLinearMap.inl ℝ E ℝ)), ?_⟩
    rintro ⟨x, b⟩ hd
    have h := hR _ hd
    have heq : (x, b) = (x, 0) + b • ((0, 1) : E × ℝ) := by simp
    rw [heq, map_add, map_smul, hf, smul_eq_mul, mul_one] at h
    change b ≤ -f (x, 0)
    linarith

end MathEconLib
