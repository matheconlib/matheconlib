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

A common pointwise error or Lipschitz bound on a nonempty menu passes to the
real supremum over that menu, without assuming the menu is finite, compact, or
admits a maximizing action. The menu must be the same on both sides of the
comparison.

No boundedness hypothesis is needed. Mathlib sets `sSup s = 0` for a real set
that is not bounded above, and a uniform error bound makes the two objectives
bounded above together, so the statements also hold in the unbounded case.

This is a general mathematical prerequisite for the deterministic and
stochastic Bellman operators discussed in MathEconLib issue #488.
-/

@[expose] public section

open NNReal

namespace MathEconLib

/-- Pointwise uniform error on a nonempty menu bounds the error of the two
suprema. Neither objective needs to attain its supremum. If neither is bounded
above, both suprema are `0` by Mathlib's convention and the bound holds because
`0 ≤ C`. -/
theorem abs_sSup_image_sub_le {A : Type*} (M : Set A) (hM : M.Nonempty)
    (f g : A → ℝ) (C : ℝ) (h : ∀ a ∈ M, |f a - g a| ≤ C) :
    |sSup (f '' M) - sSup (g '' M)| ≤ C := by
  have hC : 0 ≤ C := by
    obtain ⟨a, ha⟩ := hM
    exact (abs_nonneg _).trans (h a ha)
  by_cases hg : BddAbove (g '' M)
  swap
  · have hf : ¬ BddAbove (f '' M) := by
      rintro ⟨b, hb⟩
      apply hg
      refine ⟨b + C, ?_⟩
      rintro _ ⟨a, ha, rfl⟩
      have h₁ := (abs_le.mp (h a ha)).1
      have h₂ := hb (Set.mem_image_of_mem f ha)
      linarith
    rw [Real.sSup_of_not_bddAbove hf, Real.sSup_of_not_bddAbove hg]
    simpa using hC
  have hf : BddAbove (f '' M) := by
    obtain ⟨b, hb⟩ := hg
    refine ⟨b + C, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    have h₁ := (abs_le.mp (h a ha)).2
    have h₂ := hb (Set.mem_image_of_mem g ha)
    linarith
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
    (h : ∀ a ∈ M, LipschitzWith K (f a)) :
    LipschitzWith K (fun x => sSup ((fun a => f a x) '' M)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  refine abs_sSup_image_sub_le M hM _ _ _ ?_
  intro a ha
  have hxy := (h a ha).dist_le_mul x y
  rwa [Real.dist_eq] at hxy

end MathEconLib
