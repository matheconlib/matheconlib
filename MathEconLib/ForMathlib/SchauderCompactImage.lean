/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ForMathlib.Schauder
public import Mathlib.Analysis.Convex.TotallyBounded
public import Mathlib.Analysis.Convex.Topology

/-!
# Schauder's fixed point theorem, compact-image form

This file is an additive follow-up to `MathEconLib/ForMathlib/Schauder.lean` (Ben Eltschig's
Schauder theorem), in the spirit of the restructuring hold of MathEconLib issue #191: Ben's two
public interfaces are neither renamed, restated, nor reproved here; the declarations below are
new corollaries sitting on top of them.

The classical form in `Schauder.lean` puts compactness on the **domain**: the set `k` must be
compact. The compact-image form proved here moves the compactness onto the **image of the map**:
`k` is only assumed closed and convex, and compactness is assumed for the closed convex hull of
the image (explicit-hull form), or, in a complete uniform space, for the closure of the image
itself (complete-space form, where the hull is compact by Mazur's theorem).

The insight that the compactness hypothesis belongs on the image rather than the domain is
classical (it is the second standard form of Schauder's theorem); the formulation here was
prompted by its use in Hellerman–Xu, *Existential Modular Bootstrap* (arXiv:2612.49072), where
the domain of the compensation map is provably not norm-compact but its image is. No donor code
was consulted: the proofs below run through Ben's theorem and, for the complete-space form,
Mazur's theorem as derived from Mathlib's `TotallyBounded.convexHull`.

## The completeness correction

Mazur's theorem — the closed convex hull of a compact set is compact — needs completeness of
the ambient space (or an explicit hypothesis that the hull is compact). Mathlib at the pinned
revision has no standalone Mazur theorem; `IsCompact.isCompact_closure_convexHull` below derives
it from `TotallyBounded.convexHull` plus completeness, with `[CompleteSpace E]` explicit in the
statement. The explicit-hull forms make no completeness assumption and instead hypothesize
compactness of the closed convex hull of the image directly. No form of the theorem without
one of these two hypotheses is stated: without completeness, the general statement requires
the finite-approximation (Schauder projection / net) proof, which is not formalized here.

## Main declarations

* `ContinuousOn.exists_fixedPt_of_isConvex_isClosed_isCompact_closure_convexHull_image` and
  `Continuous.exists_fixedPt_of_isConvex_isClosed_isCompact_closure_convexHull_range`:
  the explicit-hull forms, in Ben's exact topological context.
* `IsCompact.isCompact_closure_convexHull`: Mazur's theorem in a complete uniform space.
* `ContinuousOn.exists_fixedPt_of_isConvex_isClosed_isCompact_closure_image` and
  `Continuous.exists_fixedPt_of_isConvex_isClosed_isCompact_closure_range`:
  the complete-space forms, with relative compactness of the image as the hypothesis.
-/

open Set

@[expose] public section

section ExplicitHull

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [LocallyConvexSpace ℝ E]

/-- **Schauder's fixed point theorem, compact-image form (explicit hull).**
Every continuous self-map of a nonempty *closed* convex subset `k` of a Hausdorff locally
convex topological vector space has a fixed point, provided the closed convex hull of its
image is compact. This relaxes `ContinuousOn.exists_fixedPt_of_isConvex_isCompact`, where
`k` itself must be compact, at the cost of the explicit hull-compactness hypothesis. -/
theorem ContinuousOn.exists_fixedPt_of_isConvex_isClosed_isCompact_closure_convexHull_image
    {k : Set E} (hk_closed : IsClosed k) (hk' : Convex ℝ k) (hk'' : k.Nonempty)
    {f : E → E} (hf : ContinuousOn f k) (hf' : Set.MapsTo f k k)
    (hfc : IsCompact (closure (convexHull ℝ (f '' k)))) :
    ∃ x ∈ k, f x = x := by
  have hK₀k : closure (convexHull ℝ (f '' k)) ⊆ k :=
    closure_minimal (convexHull_min (image_subset_iff.mpr hf') hk') hk_closed
  have hconv : Convex ℝ (closure (convexHull ℝ (f '' k))) :=
    (convex_convexHull ℝ (f '' k)).closure
  have hne : (closure (convexHull ℝ (f '' k))).Nonempty := by
    obtain ⟨x, hx⟩ := hk''
    exact ⟨f x, subset_trans (subset_convexHull ℝ _) subset_closure ⟨x, hx, rfl⟩⟩
  have hmaps : Set.MapsTo f (closure (convexHull ℝ (f '' k)))
      (closure (convexHull ℝ (f '' k))) :=
    fun x hx => subset_trans (subset_convexHull ℝ _) subset_closure ⟨x, hK₀k hx, rfl⟩
  obtain ⟨x, hxK₀, hfx⟩ :=
    (hf.mono hK₀k).exists_fixedPt_of_isConvex_isCompact hfc hconv hne hmaps
  exact ⟨x, hK₀k hxK₀, hfx⟩

/-- **Schauder's fixed point theorem, compact-image form (explicit hull), subtype form.**
Every continuous self-map `f : k → k` of a nonempty *closed* convex subset `k` of a Hausdorff
locally convex topological vector space has a fixed point, provided the closed convex hull of
the range of `f` (viewed in the ambient space) is compact. -/
theorem Continuous.exists_fixedPt_of_isConvex_isClosed_isCompact_closure_convexHull_range
    {k : Set E} (hk_closed : IsClosed k) (hk' : Convex ℝ k) (hk'' : k.Nonempty)
    {f : k → k} (hf : Continuous f)
    (hfc : IsCompact (closure (convexHull ℝ (Set.range fun x : k => (f x : E))))) :
    ∃ x, f x = x := by
  classical
  -- Extend `f` to a self-map `F` of the ambient space, equal to the identity off `k`.
  set F : E → E := fun x => if h : x ∈ k then (f ⟨x, h⟩ : E) else x with hF
  have hF_on : ∀ x (hx : x ∈ k), F x = (f ⟨x, hx⟩ : E) := fun x hx => dite_eq_left hx
  have hF_cont : ContinuousOn F k := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hres : Set.domRestrict k F = fun x : k => (f x : E) := by
      funext x
      exact hF_on x x.prop
    rw [hres]
    exact continuous_subtype_val.comp hf
  have hF_maps : Set.MapsTo F k k := by
    intro x hx
    rw [hF_on x hx]
    exact (f ⟨x, hx⟩).prop
  have hF_image : F '' k = Set.range fun x : k => (f x : E) := by
    apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      rw [hF_on x hx]
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro y ⟨x, rfl⟩
      exact ⟨x, x.prop, hF_on x x.prop⟩
  rw [← hF_image] at hfc
  obtain ⟨x, hx, hFx⟩ :=
    hF_cont.exists_fixedPt_of_isConvex_isClosed_isCompact_closure_convexHull_image
      hk_closed hk' hk'' hF_maps hfc
  exact ⟨⟨x, hx⟩, Subtype.ext ((hF_on x hx).symm.trans hFx)⟩

end ExplicitHull

section Mazur

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [CompleteSpace E]

/-- **Mazur's theorem.** In a complete locally convex uniform space, the closed convex hull of
a compact set is compact. (Mathlib has no standalone Mazur theorem at the pinned revision;
this derives it from `TotallyBounded.convexHull` and completeness. The `[CompleteSpace E]`
hypothesis is essential: without it, the closed convex hull of a compact set need not be
compact.) -/
theorem IsCompact.isCompact_closure_convexHull {s : Set E} (hs : IsCompact s) :
    IsCompact (closure (convexHull ℝ s)) :=
  isCompact_iff_totallyBounded_isComplete.mpr
    ⟨totallyBounded_closure.mpr hs.totallyBounded.convexHull, isClosed_closure.isComplete⟩

end Mazur

section CompleteSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [CompleteSpace E] [T2Space E]

/-- **Schauder's fixed point theorem, compact-image form (complete space).**
Every continuous self-map of a nonempty *closed* convex subset `k` of a complete Hausdorff
locally convex uniform space has a fixed point, provided the closure of its image is compact.
The compactness hypothesis sits on the image of the map, not on the domain: this is the form
used when the domain is provably not compact but the map manufactures compactness. -/
theorem ContinuousOn.exists_fixedPt_of_isConvex_isClosed_isCompact_closure_image
    {k : Set E} (hk_closed : IsClosed k) (hk' : Convex ℝ k) (hk'' : k.Nonempty)
    {f : E → E} (hf : ContinuousOn f k) (hf' : Set.MapsTo f k k)
    (hfc : IsCompact (closure (f '' k))) :
    ∃ x ∈ k, f x = x := by
  have hcomp : IsCompact (closure (convexHull ℝ (closure (f '' k)))) :=
    hfc.isCompact_closure_convexHull
  have hsub : closure (f '' k) ⊆ k :=
    closure_minimal (image_subset_iff.mpr hf') hk_closed
  have hK₀k : closure (convexHull ℝ (closure (f '' k))) ⊆ k :=
    closure_minimal (convexHull_min hsub hk') hk_closed
  have hconv : Convex ℝ (closure (convexHull ℝ (closure (f '' k)))) :=
    (convex_convexHull ℝ _).closure
  have hne : (closure (convexHull ℝ (closure (f '' k)))).Nonempty := by
    obtain ⟨x, hx⟩ := hk''
    exact ⟨f x, subset_closure (subset_convexHull ℝ _ (subset_closure ⟨x, hx, rfl⟩))⟩
  have hmaps : Set.MapsTo f (closure (convexHull ℝ (closure (f '' k))))
      (closure (convexHull ℝ (closure (f '' k)))) :=
    fun x hx => subset_closure (subset_convexHull ℝ _ (subset_closure ⟨x, hK₀k hx, rfl⟩))
  obtain ⟨x, hxK₀, hfx⟩ :=
    (hf.mono hK₀k).exists_fixedPt_of_isConvex_isCompact hcomp hconv hne hmaps
  exact ⟨x, hK₀k hxK₀, hfx⟩

/-- **Schauder's fixed point theorem, compact-image form (complete space), subtype form.**
Every continuous self-map `f : k → k` of a nonempty *closed* convex subset `k` of a complete
Hausdorff locally convex uniform space has a fixed point, provided the closure of the range
of `f` (viewed in the ambient space) is compact. -/
theorem Continuous.exists_fixedPt_of_isConvex_isClosed_isCompact_closure_range
    {k : Set E} (hk_closed : IsClosed k) (hk' : Convex ℝ k) (hk'' : k.Nonempty)
    {f : k → k} (hf : Continuous f)
    (hfc : IsCompact (closure (Set.range fun x : k => (f x : E)))) :
    ∃ x, f x = x := by
  classical
  -- Extend `f` to a self-map `F` of the ambient space, equal to the identity off `k`.
  set F : E → E := fun x => if h : x ∈ k then (f ⟨x, h⟩ : E) else x with hF
  have hF_on : ∀ x (hx : x ∈ k), F x = (f ⟨x, hx⟩ : E) := fun x hx => dite_eq_left hx
  have hF_cont : ContinuousOn F k := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hres : Set.domRestrict k F = fun x : k => (f x : E) := by
      funext x
      exact hF_on x x.prop
    rw [hres]
    exact continuous_subtype_val.comp hf
  have hF_maps : Set.MapsTo F k k := by
    intro x hx
    rw [hF_on x hx]
    exact (f ⟨x, hx⟩).prop
  have hF_image : F '' k = Set.range fun x : k => (f x : E) := by
    apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      rw [hF_on x hx]
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro y ⟨x, rfl⟩
      exact ⟨x, x.prop, hF_on x x.prop⟩
  rw [← hF_image] at hfc
  obtain ⟨x, hx, hFx⟩ :=
    hF_cont.exists_fixedPt_of_isConvex_isClosed_isCompact_closure_image
      hk_closed hk' hk'' hF_maps hfc
  exact ⟨⟨x, hx⟩, Subtype.ext ((hF_on x hx).symm.trans hFx)⟩

end CompleteSpace
