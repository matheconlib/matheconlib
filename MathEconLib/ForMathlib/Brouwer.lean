/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ForMathlib.Kakutani
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Brouwer's fixed point theorem from Kakutani–Glicksberg–Fan

Donor audit (2026-12-13): MathEconLib already carries two fixed-point donors.

* `kakutaniGlicksbergFan` (`MathEconLib.ForMathlib.Kakutani`): upper
  hemicontinuous correspondences with nonempty compact convex values on a
  nonempty compact convex subset of a Hausdorff locally convex space.
  Its `UpperHemicontinuous` is Mathlib's own definition
  (`Mathlib.Topology.Semicontinuity`), the same one used by Berge's maximum
  theorem in `MathEconLib.ForMathlib.Berge` — definition-match verified, no
  parallel notion.
* `Continuous.exists_fixedPt_of_isConvex_isCompact`
  (`MathEconLib.ForMathlib.Schauder`): single-valued continuous maps, via
  Scarf's lemma; finite-dimensional case is Brouwer.

This file records the one-line specialization of Kakutani to singleton-valued
correspondences, i.e. Brouwer in the locally convex generality, so downstream
users need not rediscover which donor applies: single-valued → Schauder or
this; correspondence-valued (best responses, argmax) → Kakutani, with Berge
supplying upper hemicontinuity of argmax correspondences.
-/

@[expose] public section

/-- **Brouwer's fixed point theorem** (locally convex form), as the
singleton-valued case of `kakutaniGlicksbergFan`: every continuous self-map
of a nonempty compact convex subset of a Hausdorff locally convex space has
a fixed point. -/
theorem Continuous.exists_fixedPt_of_isCompact_convex
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [LocallyConvexSpace ℝ E] {k : Set E} (hk : IsCompact k)
    (hk' : Convex ℝ k) (hk'' : k.Nonempty) {g : k → k} (hg : Continuous g) :
    ∃ x : k, g x = x := by
  have hU : UpperHemicontinuous (fun x : k ↦ ({(g x : E)} : Set E)) :=
    fun x ↦ (continuous_subtype_val.comp hg).continuousAt.upperHemicontinuousAt
  obtain ⟨x, hx⟩ := kakutaniGlicksbergFan hk hk' hk''
    (F := fun x : k ↦ ({(g x : E)} : Set E)) (hF := hU)
    (fun x ↦ Set.singleton_subset_iff.mpr (g x).2)
    (fun _ ↦ isCompact_singleton)
    (fun _ ↦ convex_singleton _)
    (fun _ ↦ Set.singleton_nonempty _)
  exact ⟨x, Subtype.ext (Set.mem_singleton_iff.mp hx).symm⟩
