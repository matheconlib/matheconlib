/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Analysis.Convex.Cone.Closure
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Tactic.Linarith

/-!
# Normalized separation of joint commodity and money increments
-/

public section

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
    let H : PointedCone ℝ E :=
      { carrier := {d | q d ≤ 0}
        zero_mem' := by simp
        add_mem' := by
          intro x y hx hy
          change q (x + y) ≤ 0
          rw [map_add]
          exact add_nonpos hx hy
        smul_mem' := by
          intro c x hx
          change q ((c : ℝ) • x) ≤ 0
          rw [map_smul, smul_eq_mul]
          exact mul_nonpos_of_nonneg_of_nonpos c.2 hx }
    have hcone : PointedCone.hull ℝ Δ ≤ H := Submodule.span_le.mpr hΔ
    have hclosed : IsClosed (H : Set E) := isClosed_le q.continuous continuous_const
    have h : q u ≤ 0 := closure_minimal hcone hclosed hmem
    linarith
  · intro hout
    let C := (PointedCone.hull ℝ Δ).closure
    have hc : IsClosed (C : Set E) := isClosed_closure
    obtain ⟨f, a, hf, hu⟩ := geometric_hahn_banach_closed_point C.convex hc hout
    have ha : 0 < a := by simpa using hf 0 C.zero_mem
    have hfu : 0 < f u := ha.trans hu
    refine ⟨(f u)⁻¹ • f, by simp [hfu.ne'], ?_⟩
    intro d hd
    apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hfu.le)
    by_contra! hpos
    change 0 < f d at hpos
    have hdC : d ∈ C := subset_closure (PointedCone.subset_hull hd)
    have hscaled := hf _ (PointedCone.smul_mem C (div_nonneg ha.le hpos.le) hdC)
    change f ((a / f d) • d) < a at hscaled
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hscaled
    exact (lt_irrefl _ hscaled)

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
