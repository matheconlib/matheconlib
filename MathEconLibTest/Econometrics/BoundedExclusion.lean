/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Compatibility pins for bounded-exclusion identification

Compile-time checks of the public statements of
`MathEconLibExamples.Econometrics.BoundedExclusion`, reached through the public examples umbrella.
The conditional-expectation lemmas it uses are
pinned in `MathEconLibTest.Probability.ConditionalExpectPublicImport`. Each pin fixes a
declaration's type, so an accidental change to a hypothesis or conclusion fails the build. The
final pins recompute the checked sample's identified sets from the general theorem. This module
contains only `example`s and belongs to `MathEconLibTest`.
-/

-- This module only contains `example`s, which are never public.
set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Examples.Econometrics

namespace EconometricsCompatibility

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

example {Ω' : Type*} [Fintype Ω'] (D' : BinaryInstrumentData Ω')
    (hP : D.firstStage = D'.firstStage) (hQ : D.reducedForm = D'.reducedForm) (δ : ℝ) :
    D.identifiedSlopes δ = D'.identifiedSlopes δ :=
  D.identifiedSlopes_eq_of_firstStage_eq_of_reducedForm_eq D' hP hQ δ

/-! ### Identification under arbitrary exclusion restrictions -/

example {S : Set ℝ} {β : ℝ} :
    β ∈ D.identifiedSlopesWith S ↔ D.reducedForm - β * D.firstStage ∈ S :=
  D.mem_identifiedSlopesWith_iff

example (S : Set ℝ) :
    D.identifiedSlopesWith S = (fun β ↦ D.reducedForm - β * D.firstStage) ⁻¹' S :=
  D.identifiedSlopesWith_eq_preimage S

example (δ : ℝ) : D.identifiedSlopes δ = D.identifiedSlopesWith (Set.Icc (-δ) δ) :=
  D.identifiedSlopes_eq_identifiedSlopesWith_Icc δ

example {S : Set ℝ} (hfirst : D.firstStage = 0) (hS : D.reducedForm ∈ S) :
    D.identifiedSlopesWith S = Set.univ :=
  D.identifiedSlopesWith_eq_univ_of_firstStage_eq_zero hfirst hS

example {S : Set ℝ} (hfirst : D.firstStage = 0) (hS : D.reducedForm ∉ S) :
    D.identifiedSlopesWith S = ∅ :=
  D.identifiedSlopesWith_eq_empty_of_firstStage_eq_zero hfirst hS

-- A client can use Mathlib set operations directly after rewriting to the preimage.
example {S T : Set ℝ} (h : S ⊆ T) :
    D.identifiedSlopesWith S ⊆ D.identifiedSlopesWith T := by
  rw [D.identifiedSlopesWith_eq_preimage, D.identifiedSlopesWith_eq_preimage]
  exact Set.preimage_mono h

example (S T : Set ℝ) :
    D.identifiedSlopesWith (S ∩ T) = D.identifiedSlopesWith S ∩ D.identifiedSlopesWith T := by
  ext β
  simp only [D.mem_identifiedSlopesWith_iff, Set.mem_inter_iff]

example : D.identifiedSlopesWith ∅ = ∅ := by
  rw [D.identifiedSlopesWith_eq_preimage, Set.preimage_empty]

example : D.identifiedSlopesWith Set.univ = Set.univ := by
  rw [D.identifiedSlopesWith_eq_preimage, Set.preimage_univ]

-- Reversing instrument labels reverses both contrasts and the support restriction.
example {Ω' : Type*} [Fintype Ω'] (D' : BinaryInstrumentData Ω')
    (hP : D'.firstStage = -D.firstStage) (hQ : D'.reducedForm = -D.reducedForm)
    (S : Set ℝ) :
    D'.identifiedSlopesWith ((fun γ : ℝ ↦ -γ) ⁻¹' S) = D.identifiedSlopesWith S := by
  ext β
  rw [D'.mem_identifiedSlopesWith_iff, D.mem_identifiedSlopesWith_iff, hP, hQ]
  change -(-D.reducedForm - β * -D.firstStage) ∈ S ↔
    D.reducedForm - β * D.firstStage ∈ S
  rw [show -(-D.reducedForm - β * -D.firstStage) = D.reducedForm - β * D.firstStage by ring]

end Identification

/-! ### Empirical laws -/

example {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → Bool) (p q : ι → ℝ)
    (hz : Function.Surjective z) (b : Bool) (X : ι → ℝ) :
    (BinaryInstrumentData.empirical z p q hz).groupMean b X =
      ((Finset.univ.filter fun i ↦ z i = b).card : ℝ)⁻¹ *
        ∑ i ∈ Finset.univ.filter (fun i ↦ z i = b), X i :=
  BinaryInstrumentData.empirical_groupMean z p q hz b X

/-! ### The checked sample -/

example : BoundedExclusionExamples.sample.identifiedSlopes 0 = {-2} :=
  BoundedExclusionExamples.sample_identifiedSlopes_zero

example : BoundedExclusionExamples.sample.identifiedSlopes 1 = Set.Icc (-3) (-1) :=
  BoundedExclusionExamples.sample_identifiedSlopes_one

example : BoundedExclusionExamples.sample.identifiedSlopes 2 = Set.Icc (-4) 0 :=
  BoundedExclusionExamples.sample_identifiedSlopes_two

example : IsLeast {δ | (0 : ℝ) ∈ BoundedExclusionExamples.sample.identifiedSlopes δ} 2 :=
  BoundedExclusionExamples.sample_breakdown

/-! ### The sample without a first stage -/

example : BoundedExclusionExamples.flatSample.firstStage = 0 :=
  BoundedExclusionExamples.flatSample_firstStage

example : BoundedExclusionExamples.flatSample.identifiedSlopes 0 = ∅ :=
  BoundedExclusionExamples.flatSample_identifiedSlopes_zero

example : BoundedExclusionExamples.flatSample.identifiedSlopes 2 = Set.univ :=
  BoundedExclusionExamples.flatSample_identifiedSlopes_two

/-! ### Set-valued exclusion regressions -/

open BoundedExclusionExamples

example : sample.identifiedSlopesWith (Set.Icc 0 1) = Set.Icc (-3) (-2) :=
  sample_identifiedSlopesWith_oneSided

example : sample.identifiedSlopesWith ({-1, 1} : Set ℝ) = {-3, -1} :=
  sample_identifiedSlopesWith_twoPoint

example : flatSample.identifiedSlopesWith ({-2} : Set ℝ) = Set.univ := by
  apply flatSample.identifiedSlopesWith_eq_univ_of_firstStage_eq_zero flatSample_firstStage
  rw [flatSample_reducedForm]
  exact Set.mem_singleton _

example : flatSample.identifiedSlopesWith ({0} : Set ℝ) = ∅ := by
  apply flatSample.identifiedSlopesWith_eq_empty_of_firstStage_eq_zero flatSample_firstStage
  rw [flatSample_reducedForm, Set.mem_singleton_iff]
  norm_num

example : sample.identifiedSlopes (-1) = ∅ := by
  ext β
  rw [sample.mem_identifiedSlopes_iff]
  constructor
  · intro h
    linarith [abs_nonneg (sample.reducedForm - β * sample.firstStage)]
  · simp

end EconometricsCompatibility
