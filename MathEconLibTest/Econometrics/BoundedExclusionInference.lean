/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

import MathEconLibExamples.Econometrics.BoundedExclusionInference
import Mathlib.Tactic.NormNum

/-! # Shapes and coverage of confidence regions under bounded exclusion -/

set_option linter.privateModule false

open MeasureTheory ProbabilityTheory
open MathEconLib.Examples.Econometrics
open MathEconLib.Examples.Econometrics.BoundedExclusionInference

/-- A first stage of zero with a clear reduced form excludes only the slopes between -2 and 2. -/
example : region 0 (1, 1) (3, 0) = Set.Iic (-2) ∪ Set.Ici 2 := by
  rw [region_eq_union (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- A strong first stage gives a bounded region. -/
example : region 0 (1, 1) (3, 2) ⊆ Set.Icc (-4) 4 := by
  refine (region_subset_Icc (by norm_num)).trans_eq ?_
  norm_num

/-- With both estimates within their radii of zero, no slope is excluded. -/
example : region 0 (1, 1) (1, 1) = Set.univ :=
  region_eq_univ_iff.mpr (by norm_num)

/-- A first-stage interval that touches zero gives one half-line. -/
example : region 0 (1, 1) (3, 1) = Set.Ici 1 := by
  rw [region_eq_Ici (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- A first stage known to be zero with a clear reduced form excludes every slope. -/
example : region 0 (1, 0) (3, 0) = ∅ :=
  (region_eq_empty_iff (by norm_num) le_rfl).mpr (by norm_num)

/-- With zero radii and exact exclusion, the projection is the Wald ratio. -/
example : ⋃ p ∈ box (0, 0) (3, 1), slopes 0 p = {3} := by
  rw [projection_eq le_rfl le_rfl le_rfl]
  ext β
  simpa [region, eq_comm] using sub_eq_zero (a := 3) (b := β)

/-- With zero radii and no first stage, the projection is empty. -/
example : ⋃ p ∈ box (0, 0) (3, 0), slopes 0 p = ∅ := by
  rw [projection_eq le_rfl le_rfl le_rfl, region_eq_empty_iff (by norm_num) le_rfl]
  norm_num

/-- A negative reduced form reflects the region. -/
example : region 0 (1, 1) (-3, 2) ⊆ Set.Icc (-4) 4 := by
  rw [region_neg 0 (1, 1) (3, 2)]
  refine (Set.neg_subset_neg.mpr ((region_subset_Icc (by norm_num)).trans_eq rfl)).trans_eq ?_
  norm_num

/-- The box misses the pair (-3, -1) but contains its sign reversal, so the region still covers. -/
example : ((-3 : ℝ), (-1 : ℝ)) ∉ box (1, 1) (3, 1) ∧
    ∀ δ, slopes δ (-3, -1) ⊆ region δ (1, 1) (3, 1) :=
  ⟨fun h => by norm_num [box] at h, forall_slopes_subset_region_iff.mpr (by norm_num)⟩

/-- The box can miss both a pair and its sign reversal while the region still covers. -/
example : ((1 : ℝ), (1 : ℝ)) ∉ box (0, 0) (1 / 2, 1 / 2) ∧
    ((-1 : ℝ), (-1 : ℝ)) ∉ box (0, 0) (1 / 2, 1 / 2) ∧
    ∀ δ, slopes δ (1, 1) ⊆ region δ (0, 0) (1 / 2, 1 / 2) :=
  ⟨fun h => by norm_num [box] at h, fun h => by norm_num [box] at h,
    forall_slopes_subset_region_iff.mpr (by norm_num)⟩

/-- Contrasts of the right size but with the wrong relative sign are not covered. -/
example : ¬ ∀ δ, slopes δ (-3, 2) ⊆ region δ (1, 1) (3, 2) :=
  mt forall_slopes_subset_region_iff.mp (by norm_num)

/-- The bounded-exclusion sample has first stage 1 and the flat sample has first stage 0. The
same radii give the same guarantee for both, at every exclusion bound. -/
example (r : ℝ × ℝ) :
    ((gaussianReal (-2) 1).prod (gaussianReal 1 1)).real {x | ∃ δ,
        ¬ BoundedExclusionExamples.sample.identifiedSlopes δ ⊆ region δ r x} ≤
      1 - (gaussianReal 0 1).real (Set.Icc (-r.1) r.1) *
        (gaussianReal 0 1).real (Set.Icc (-r.2) r.2) ∧
    ((gaussianReal (-2) 1).prod (gaussianReal 0 1)).real {x | ∃ δ,
        ¬ BoundedExclusionExamples.flatSample.identifiedSlopes δ ⊆ region δ r x} ≤
      1 - (gaussianReal 0 1).real (Set.Icc (-r.1) r.1) *
        (gaussianReal 0 1).real (Set.Icc (-r.2) r.2) := by
  have h := failure_le_normal BoundedExclusionExamples.sample r (1, 1)
  have h' := failure_le_normal BoundedExclusionExamples.flatSample r (1, 1)
  rw [BoundedExclusionExamples.sample_reducedForm,
    BoundedExclusionExamples.sample_firstStage] at h
  rw [BoundedExclusionExamples.flatSample_reducedForm,
    BoundedExclusionExamples.flatSample_firstStage] at h'
  exact ⟨h, h'⟩
