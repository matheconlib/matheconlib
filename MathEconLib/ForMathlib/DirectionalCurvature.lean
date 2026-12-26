/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Convex.Basic

/-!
# Tangent bounds from directional curvature

A differentiable real-valued function whose derivative decreases along every
line lies below each tangent hyperplane on its convex domain.
-/

@[expose] public section

noncomputable section

open Set
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A differentiable real-valued function with nonpositive directional change in
its derivative lies below each of its tangent hyperplanes on a convex set. -/
theorem Convex.le_tangent_of_directional_curvature {P : Set V} (hP : Convex ℝ P)
    {e : V → ℝ} {g : V → V →L[ℝ] ℝ}
    (he : ∀ p ∈ P, HasFDerivAt e (g p) p)
    (hcurve : ∀ (p v : V) (t : ℝ), p + t • v ∈ P → ∃ a : ℝ, a ≤ 0 ∧
      HasDerivAt (fun s : ℝ ↦ g (p + s • v) v) a t)
    {p q : V} (hp : p ∈ P) (hq : q ∈ P) : e q ≤ e p + g p (q - p) := by
  let v := q - p
  let r (t : ℝ) := p + t • v
  have hr (t) (ht : t ∈ Icc (0 : ℝ) 1) : r t ∈ P := hP.add_smul_sub_mem hp hq ht
  have dr (t : ℝ) : HasDerivAt r v t := by
    simpa [r] using ((hasDerivAt_id t).smul_const v).const_add p
  have de (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s ↦ e (r s)) (g (r t) v) t :=
    (he (r t) (hr t ht)).comp_hasDerivAt t (dr t)
  have dg (t) (ht : t ∈ Icc (0 : ℝ) 1) : ∃ a : ℝ, a ≤ 0 ∧
      HasDerivAt (fun s ↦ g (r s) v) a t := hcurve p v t (hr t ht)
  have anti : AntitoneOn (fun t ↦ g (r t) v) (Icc 0 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
      (fun t ht ↦ (dg t ht).choose_spec.2.continuousAt.continuousWithinAt)
      (f' := fun t ↦ deriv (fun s ↦ g (r s) v) t)
    · intro t ht
      exact (dg t (interior_subset ht)).choose_spec.2.differentiableAt.hasDerivAt.hasDerivWithinAt
    · intro t ht
      rw [(dg t (interior_subset ht)).choose_spec.2.deriv]
      exact (dg t (interior_subset ht)).choose_spec.1
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have dk (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ ↦ e (r s) - s * g (r 0) v) (g (r t) v - g (r 0) v) t := by
    simpa [Pi.sub_apply] using (de t ht).fun_sub ((hasDerivAt_id t).mul_const (g (r 0) v))
  have hk : AntitoneOn (fun s : ℝ ↦ e (r s) - s * g (r 0) v) (Icc 0 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
      (fun t ht ↦ (dk t ht).continuousAt.continuousWithinAt)
      (f' := fun t ↦ g (r t) v - g (r 0) v)
    · exact fun t ht ↦ (dk t (interior_subset ht)).hasDerivWithinAt
    · exact fun t ht ↦ sub_nonpos.mpr (anti hzero (interior_subset ht) (interior_subset ht).1)
  have h := hk hzero hone zero_le_one
  simp [r, v] at h
  simpa [map_sub] using h
