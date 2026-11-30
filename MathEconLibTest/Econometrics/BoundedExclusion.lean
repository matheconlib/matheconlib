/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples.Econometrics.BoundedExclusion

/-!
# Compatibility pins for bounded-exclusion identification

Compile-time checks of the public statements of
`MathEconLibExamples.Econometrics.BoundedExclusion` and of the conditional-expectation lemmas in
`MathEconLib.Probability.FinDist.ConditionalExpect` that it uses. Each pin fixes a declaration's
type, so an accidental change to a hypothesis or conclusion fails the build. The final pins
recompute the checked sample's identified sets from the general theorem. This module contains only
`example`s and belongs to `MathEconLibTest`.
-/

-- This module only contains `example`s, which are never public.
set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Examples.Econometrics

namespace EconometricsCompatibility

/-! ### Conditional expectations on finite laws -/

example {α : Type*} [Fintype α] (d : FinDist α) (e : Set α) [DecidablePred (· ∈ e)]
    (hpos : 0 < d.probEvent e) (f : α → ℝ) :
    (d.conditionalOn e hpos).expect f =
      (d.probEvent e)⁻¹ • ∑ x ∈ Finset.univ.filter (fun x : α ↦ x ∈ e), d x • f x :=
  FinDist.expect_conditionalOn d e hpos f

example {α : Type*} [Fintype α] [Nonempty α] (e : Set α) [DecidablePred (· ∈ e)]
    (hpos : 0 < (FinDist.uniform : FinDist α).probEvent e) (f : α → ℝ) :
    ((FinDist.uniform : FinDist α).conditionalOn e hpos).expect f =
      ((Finset.univ.filter (fun x : α ↦ x ∈ e)).card : ℝ)⁻¹ •
        ∑ x ∈ Finset.univ.filter (fun x : α ↦ x ∈ e), f x :=
  FinDist.expect_conditionalOn_uniform e hpos f

/-! ### Identification under bounded exclusion -/

section Identification

variable {Ω : Type*} [Fintype Ω] (D : BinaryInstrumentData Ω)

example {α β : ℝ} {U : Ω → ℝ} (h : D.IsLinearModel α β U) :
    D.contrast U = D.reducedForm - β * D.firstStage :=
  D.contrast_residual h

example {δ β : ℝ} : β ∈ D.identifiedSlopes δ ↔ |D.reducedForm - β * D.firstStage| ≤ δ :=
  D.mem_identifiedSlopes_iff

example {δ : ℝ} (hfirst : D.firstStage ≠ 0) :
    D.identifiedSlopes δ =
      Set.Icc (D.waldRatio - δ / |D.firstStage|) (D.waldRatio + δ / |D.firstStage|) :=
  D.identifiedSlopes_eq_Icc hfirst

example (hfirst : D.firstStage ≠ 0) : D.identifiedSlopes 0 = {D.waldRatio} :=
  D.identifiedSlopes_zero hfirst

example (β : ℝ) :
    IsLeast {δ | β ∈ D.identifiedSlopes δ} |D.reducedForm - β * D.firstStage| :=
  D.isLeast_mem_identifiedSlopes β

example : IsLeast {δ | (0 : ℝ) ∈ D.identifiedSlopes δ} |D.reducedForm| :=
  D.isLeast_zero_mem_identifiedSlopes

example {δ c : ℝ} (hfirst : D.firstStage ≠ 0) (hδ : 0 ≤ δ) :
    D.identifiedSlopes δ ⊆ Set.Iio c ↔ D.waldRatio + δ / |D.firstStage| < c :=
  D.identifiedSlopes_subset_Iio_iff hfirst hδ

example {δ c : ℝ} (hfirst : D.firstStage ≠ 0) (hδ : 0 ≤ δ) :
    D.identifiedSlopes δ ⊆ Set.Ioi c ↔ c < D.waldRatio - δ / |D.firstStage| :=
  D.identifiedSlopes_subset_Ioi_iff hfirst hδ

example {δ : ℝ} {U : Ω → ℝ} :
    D.MeanExclusionWithin δ U ↔
      ∃ γ ε, |γ| ≤ δ ∧ D.contrast ε = 0 ∧ ∀ ω, U ω = γ * D.instrumentIndicator ω + ε ω :=
  D.meanExclusionWithin_iff_exists_directEffect

end Identification

/-! ### The checked sample -/

example : BoundedExclusionExamples.sample.identifiedSlopes 0 = {-2} :=
  BoundedExclusionExamples.sample_identifiedSlopes_zero

example : BoundedExclusionExamples.sample.identifiedSlopes 1 = Set.Icc (-3) (-1) :=
  BoundedExclusionExamples.sample_identifiedSlopes_one

example : BoundedExclusionExamples.sample.identifiedSlopes 2 = Set.Icc (-4) 0 :=
  BoundedExclusionExamples.sample_identifiedSlopes_two

example : IsLeast {δ | (0 : ℝ) ∈ BoundedExclusionExamples.sample.identifiedSlopes δ} 2 :=
  BoundedExclusionExamples.sample_breakdown

example {pHat qHat εP εQ δ β : ℝ} (hP : 0 ≤ εP) (hQ : 0 ≤ εQ) (hδ : 0 ≤ δ) :
    β ∈ ContrastBox.compatibleSlopes pHat qHat εP εQ δ ↔
      |qHat - β * pHat| ≤ δ + εQ + |β| * εP :=
  ContrastBox.mem_compatibleSlopes_iff hP hQ hδ

example {Ω : Type*} [Fintype Ω] (D : BinaryInstrumentData Ω) {δ : ℝ} (hδ : 0 ≤ δ) :
    ContrastBox.compatibleSlopes D.firstStage D.reducedForm 0 0 δ = D.identifiedSlopes δ :=
  ContrastBox.compatibleSlopes_zero_radii D hδ

end EconometricsCompatibility
