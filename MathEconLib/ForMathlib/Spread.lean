/-
Copyright (c) 2026 Feng Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Feng Lin
-/
module

public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Normed.Group.Pointwise
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# The spread of a real-valued function

The spread of a function with bounded range is its supremum minus its infimum. The spread of
`v - w` measures how far two functions are from differing by a constant. For two positive functions,
the spread of the difference of their logs is Hilbert's projective distance.

The declarations keep the namespace `MathEconLib.BirkhoffHopf`, where they were first used. They
need no measure theory.

## Main definitions

* `MathEconLib.BirkhoffHopf.spread`: Supremum minus infimum of a function with bounded range.

## Main statements

* `MathEconLib.BirkhoffHopf.spread_eq_iSup_sub_iInf`: The spread as a supremum minus an infimum.
* `MathEconLib.BirkhoffHopf.spread_eq_zero_iff`: Zero spread means that the function is constant.
* `MathEconLib.BirkhoffHopf.spread_add_const`: Adding a constant does not change the spread.
* `MathEconLib.BirkhoffHopf.spread_sub_comm` and `MathEconLib.BirkhoffHopf.spread_sub_le_add`:
  Symmetry and the triangle inequality for the spread of a difference.

## Tags

spread, oscillation, span seminorm, Hilbert metric
-/

@[expose] public noncomputable section

namespace MathEconLib.BirkhoffHopf

variable {S : Type*}

/-- The spread of a real-valued function: its supremum minus its infimum when the range is bounded,
see `spread_eq_iSup_sub_iInf`. On an unbounded range `Metric.diam` returns zero, so statements about
`spread` are meaningful only for functions with bounded range. -/
def spread (v : S → ℝ) : ℝ :=
  Metric.diam (Set.range v)

theorem spread_nonneg (v : S → ℝ) : 0 ≤ spread v := by
  exact Metric.diam_nonneg

/-- On a bounded range, the spread is the supremum minus the infimum. -/
theorem spread_eq_iSup_sub_iInf {v : S → ℝ} (hv : Bornology.IsBounded (Set.range v)) :
    spread v = (⨆ s, v s) - ⨅ s, v s := by
  exact Real.diam_eq hv

/-- Any two values of a function with bounded range differ by at most its spread. -/
theorem abs_sub_le_spread {v : S → ℝ} (hv : Bornology.IsBounded (Set.range v)) (s t : S) :
    |v s - v t| ≤ spread v := by
  rw [← Real.dist_eq]
  exact Metric.dist_le_diam_of_mem hv (Set.mem_range_self s) (Set.mem_range_self t)

/-- A bound on all ordered differences bounds the spread. -/
theorem spread_le [Nonempty S] {v : S → ℝ} {c : ℝ} (h : ∀ s t, v s - v t ≤ c) :
    spread v ≤ c := by
  refine Metric.diam_le_of_forall_dist_le_of_nonempty (Set.range_nonempty v) ?_
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
  rw [Real.dist_eq, abs_le]
  exact ⟨by simpa only [neg_sub] using neg_le_neg (h t s), h s t⟩

/-- A function with bounded range has zero spread exactly when it is constant. -/
theorem spread_eq_zero_iff {v : S → ℝ} (hv : Bornology.IsBounded (Set.range v)) :
    spread v = 0 ↔ ∀ s t, v s = v t := by
  constructor
  · intro h s t
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (h ▸ abs_sub_le_spread hv s t))
  · intro h
    refine le_antisymm (Metric.diam_le_of_forall_dist_le le_rfl ?_) (spread_nonneg v)
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    rw [h s t, dist_self]

/-- Adding a constant does not change the spread. -/
theorem spread_add_const (v : S → ℝ) (c : ℝ) : spread (fun s ↦ v s + c) = spread v := by
  unfold spread
  rw [show Set.range (fun s ↦ v s + c) = (fun x : ℝ ↦ x + c) '' Set.range v by
    rw [← Set.range_comp]; rfl]
  exact (isometry_add_right c).diam_image _

/-- The spread of a difference does not depend on the order. -/
theorem spread_sub_comm (v w : S → ℝ) : spread (v - w) = spread (w - v) := by
  unfold spread
  rw [← neg_sub w v, show Set.range (-(w - v)) = (fun x : ℝ ↦ -x) '' Set.range (w - v) by
    rw [← Set.range_comp]; rfl]
  exact (isometry_neg (G := ℝ)).diam_image _

/-- The difference of two functions with bounded range has bounded range. -/
theorem isBounded_range_sub {v w : S → ℝ} (hv : Bornology.IsBounded (Set.range v))
    (hw : Bornology.IsBounded (Set.range w)) : Bornology.IsBounded (Set.range (v - w)) :=
  (hv.sub hw).subset (by
    rintro _ ⟨i, rfl⟩
    exact Set.sub_mem_sub (Set.mem_range_self i) (Set.mem_range_self i))

/-- The triangle inequality for the spread of a difference. -/
theorem spread_sub_le_add {u v w : S → ℝ}
    (h₁ : Bornology.IsBounded (Set.range (u - v))) (h₂ : Bornology.IsBounded (Set.range (v - w))) :
    spread (u - w) ≤ spread (u - v) + spread (v - w) := by
  rcases isEmpty_or_nonempty S with hS | hS
  · simp [spread, Set.range_eq_empty]
  apply spread_le
  intro s t
  have a := (abs_le.mp (abs_sub_le_spread h₁ s t)).2
  have b := (abs_le.mp (abs_sub_le_spread h₂ s t)).2
  simp only [Pi.sub_apply] at a b ⊢
  linarith

end MathEconLib.BirkhoffHopf
