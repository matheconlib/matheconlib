/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Linarith

/-!
# Uniform bounds for suprema over a fixed menu

A nonempty menu with bounded-above objective values admits a real supremum.
A common pointwise error or Lipschitz bound passes to this supremum, without
assuming the menu is finite, compact, or admits a maximizing action.
The menu must be the same on both sides of the comparison.

This is a general mathematical prerequisite for the deterministic and
stochastic Bellman operators discussed in MathEconLib issue #488.
-/

@[expose] public section

open NNReal

namespace MathEconLib

/-- Pointwise uniform error on a nonempty menu bounds the error of the two
suprema. Neither objective needs to attain its supremum. -/
theorem abs_sSup_image_sub_le {A : Type*} (M : Set A) (hM : M.Nonempty)
    (f g : A → ℝ) (hf : BddAbove (f '' M)) (hg : BddAbove (g '' M))
    (C : ℝ) (h : ∀ a ∈ M, |f a - g a| ≤ C) :
    |sSup (f '' M) - sSup (g '' M)| ≤ C := by
  have hfg : sSup (f '' M) ≤ sSup (g '' M) + C := by
    apply csSup_le (hM.image f)
    rintro _ ⟨a, ha, rfl⟩
    have h₁ := (abs_le.mp (h a ha)).2
    have h₂ := le_csSup hg (Set.mem_image_of_mem g ha)
    linarith
  have hgf : sSup (g '' M) ≤ sSup (f '' M) + C := by
    apply csSup_le (hM.image g)
    rintro _ ⟨a, ha, rfl⟩
    have h₁ := (abs_le.mp (h a ha)).1
    have h₂ := le_csSup hf (Set.mem_image_of_mem f ha)
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The supremum of a family of uniformly Lipschitz real objectives on a fixed
nonempty menu inherits the common Lipschitz constant. -/
theorem lipschitzWith_sSup_image {A X : Type*} [PseudoMetricSpace X]
    (M : Set A) (hM : M.Nonempty) (f : A → X → ℝ) (K : ℝ≥0)
    (hb : ∀ x, BddAbove ((fun a => f a x) '' M))
    (h : ∀ a ∈ M, LipschitzWith K (f a)) :
    LipschitzWith K (fun x => sSup ((fun a => f a x) '' M)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  apply abs_sSup_image_sub_le M hM _ _ (hb x) (hb y)
  intro a ha
  have hxy := (h a ha).dist_le_mul x y
  rwa [Real.dist_eq] at hxy

end MathEconLib
