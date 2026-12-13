/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ForMathlib.Berge
public import MathEconLib.ForMathlib.Brouwer

/-!
# Controls for Berge's maximum theorem

Positive control: constant feasible set, value function continuous by
`Berge.continuous_maxValue`, argmax upper hemicontinuous.
Falsifier: a feasible correspondence jumping at `0` (neither upper nor lower
hemicontinuous there) whose value function is discontinuous — hemicontinuity
cannot simply be dropped.
Boundary: singleton feasible set, argmax is that singleton.
-/

@[expose] public section

open Filter Topology
open MathEconLib.Berge

namespace MathEconLibTest.Berge

/-- Positive control: `C θ = {0}`, `f θ x = θ + x`, value `θ`. -/
example : Continuous (maxValue (fun _ : ℝ ↦ ({0} : Set ℝ)) (fun θ x ↦ θ + x)) := by
  refine continuous_maxValue (fun _ ↦ isCompact_singleton)
    (fun _ ↦ Set.singleton_nonempty 0)
    (by continuity) ?_ ?_
  · intro θ U hU
    exact Filter.Eventually.of_forall fun _ ↦ hU
  · rw [lowerHemicontinuous_iff]
    intro θ
    rw [lowerHemicontinuousAt_iff]
    intro U _ hmeet
    exact Filter.Eventually.of_forall fun _ ↦ hmeet

/-- Boundary: argmax over a singleton is the singleton. -/
example (θ : ℝ) :
    argmaxSet (fun _ : ℝ ↦ ({0} : Set ℝ)) (fun θ x ↦ θ + x) θ = {0} := by
  ext x
  simp only [argmaxSet, Set.mem_setOf_eq, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩

/-- Falsifier: feasible set jumps from `{0}` at `θ = 0` to `{1}` elsewhere;
the value function jumps from `0` to `1`, so Berge's conclusion fails
without hemicontinuity. -/
example : ¬ Continuous
    (maxValue (fun θ : ℝ ↦ if θ = 0 then ({0} : Set ℝ) else {1})
      (fun _ x ↦ x)) := by
  intro h
  have hval : ∀ θ : ℝ, maxValue (fun θ : ℝ ↦ if θ = 0 then ({0} : Set ℝ) else {1})
      (fun _ x ↦ x) θ = if θ = 0 then 0 else 1 := by
    intro θ
    by_cases hθ : θ = 0 <;> simp [maxValue, hθ]
  have hcont := h.continuousAt (x := (0 : ℝ))
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hδ'⟩ := hcont (1 / 2) (by norm_num)
  have hnear := hδ' (show dist (δ / 2) (0 : ℝ) < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  rw [hval, hval] at hnear
  have hne : δ / 2 ≠ 0 := ne_of_gt (half_pos hδ)
  simp only [hne, ↓reduceIte, if_true] at hnear
  rw [Real.dist_eq] at hnear
  norm_num at hnear

end MathEconLibTest.Berge
