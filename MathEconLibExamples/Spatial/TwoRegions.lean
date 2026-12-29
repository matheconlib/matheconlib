/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLibExamples.Spatial.Sequential
public import MathEconLib.Probability.FinDist.Measure
import Mathlib.Tactic.NormNum

/-!
# Two plants and two regions

One plant is three times as large as the other. A fair coin selects the favored region.
An independent fair coin determines whether the two plants have to locate together.
The unequal plant sizes affect raw concentration but disappear from the adjusted mean.

This is a numerical application of Ellison and Glaeser (1997), Proposition 1 and equation (5).
-/

@[expose] public section
noncomputable section

open MathEconLib.Probability MathEconLib.Spatial.EllisonGlaeser

namespace MathEconLibExamples.EllisonGlaeser.TwoRegions

/-- The favored region receives three quarters of the location probability. -/
def regional (favored : Bool) : FinDist Bool :=
  ⟨fun i ↦ if i = favored then 3 / 4 else 1 / 4,
    fun i ↦ by cases i <;> cases favored <;> norm_num,
    by cases favored <;> norm_num [Fintype.sum_bool]⟩

/-- When the link is present, both plants use the same location draw. -/
def labels (linked plant : Bool) : Bool := if linked then true else plant

private lemma regional_apply (w i : Bool) : regional w i = if i = w then 3 / 4 else 1 / 4 := rfl

private lemma links : LinkedWith FinDist.uniform labels (1 / 2) := by
  intro j k hjk
  cases j <;> cases k <;> norm_num [FinDist.expect, Fintype.sum_bool, labels] at *

private lemma moments :
    NaturalAdvantage FinDist.uniform.toMeasure regional FinDist.uniform (1 / 4) := by
  refine ⟨fun _ ↦ measurable_of_finite _, ?_, ?_⟩ <;> intro i <;>
    rw [← FinDist.expect_eq_integral] <;> cases i <;>
    norm_num [FinDist.expect, Fintype.sum_bool, regional_apply]

/-- The plant weights are (1/4, 3/4). Raw concentration averages 55/128. -/
theorem raw_mean :
    (∫ w, draw FinDist.uniform labels (regional w)
      (fun v ↦ raw FinDist.uniform ((regional true).map v))
      ∂(FinDist.uniform.toMeasure)) = 55 / 128 := by
  rw [(expected_raw moments links (regional true)).2]
  norm_num [FinDist.herfindahl, Fintype.sum_bool, regional_apply, combined]

/-- The adjusted mean is 1/4 + 1/2 − (1/4)(1/2) = 5/8. -/
theorem index_mean :
    (∫ w, draw FinDist.uniform labels (regional w) (ofLocations FinDist.uniform (regional true))
      ∂(FinDist.uniform.toMeasure)) = 5 / 8 := by
  rw [unbiased moments links (regional true)] <;>
    norm_num [FinDist.herfindahl, Fintype.sum_bool, regional_apply, combined]

/-- Profit shifters of three and one implement the same experiment when plants enter
in order and maximize profit subject to their links. -/
theorem sequential_mean :
    (∫ w : Bool, sequentialDraw FinDist.uniform labels (fun i : Bool ↦ if i = w then 3 else 1)
      (ofLocations FinDist.uniform (regional true)) ∂(FinDist.uniform.toMeasure)) = 5 / 8 := by
  have h (w i : Bool) : 0 < (if i = w then (3 : ℝ) else 1) := by split <;> norm_num
  have hr (w i : Bool) :
      (if i = w then (3 : ℝ) else 1) / (∑ j : Bool, if j = w then (3 : ℝ) else 1) =
        regional w i := by
    cases w <;> cases i <;> norm_num [regional_apply, Fintype.sum_bool]
  refine (sequential_unbiased (a := 1 / 4) (fun w i : Bool ↦ if i = w then 3 else 1)
    h FinDist.uniform (regional true) ?_ ?_ ?_ links ?_ ?_).trans ?_
  · simp_rw [hr]
    exact moments.measurable
  · simp_rw [hr]
    exact moments.mean
  · simp_rw [hr]
    exact moments.variance
  · norm_num [FinDist.herfindahl, Fintype.sum_bool]
  · norm_num [FinDist.herfindahl, Fintype.sum_bool, regional_apply]
  · norm_num [combined]

end MathEconLibExamples.EllisonGlaeser.TwoRegions
