/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.CausalInference.PotentialResponse
public import MathEconLib.Identification
public import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivitySharp
import Mathlib.Tactic.Linarith

/-!
# Sensitivity identification through the shared model interface

The observation map selects each unit's realized adoption history at every date.
Admissibility imposes the timing and trend restrictions; reproducing the entire
observed panel is a separate observational-fiber condition. The same compatible
schedule determines both the ATT and the target's untreated follow-up mean.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity

variable {Ω C : Type*} [Fintype Ω]

/-- Select realized adoption histories separately at each date. -/
def observedSchedule (D : Panel Ω) (Y : Schedule Ω) : ℤ → Ω → ℝ :=
  fun s ↦ MathEconLib.CausalInference.PotentialResponse.select (fun k ↦ Y k s) D.cohort

/-- Reproducing the observations is exactly the existing consistency restriction. -/
theorem observedSchedule_eq_iff {D : Panel Ω} {Y : Schedule Ω} :
    observedSchedule D Y = D.observed ↔ Design.Consistent D Y := by
  constructor
  · intro h s i
    exact (congrFun (congrFun h s) i).symm
  · intro h
    funext s i
    exact (h s i).symm

namespace Design

variable {D : Panel Ω} (A : Design D C)

/-- Causal restrictions on candidate schedules, before conditioning on observations. -/
def admissible (δ : C → ℝ) : Set (Schedule Ω) :=
  {Y | A.Limited Y ∧ ∀ c, |A.gap Y c| ≤ δ c}

/-- The public identified-set interface and the original schedule definition agree. -/
theorem identifiedSet_ec1_eq (δ : C → ℝ) :
    MathEconLib.Identification.identifiedSet (A.admissible δ)
      (observedSchedule D) A.att D.observed = A.identifiedSet δ := by
  ext θ
  rw [MathEconLib.Identification.mem_identifiedSet]
  constructor
  · rintro ⟨Y, hY, hobs, hθ⟩
    exact ⟨Y, ⟨observedSchedule_eq_iff.mp hobs, hY⟩, hθ⟩
  · rintro ⟨Y, hY, hθ⟩
    exact ⟨Y, hY.2, observedSchedule_eq_iff.mpr hY.1, hθ⟩

/-- Sharp sensitivity identification as an instance of the public interface. -/
theorem identifiedSet_public_eq (δ : C → ℝ) :
    MathEconLib.Identification.identifiedSet (A.admissible δ)
      (observedSchedule D) A.att D.observed = band A.contrast δ := by
  rw [A.identifiedSet_ec1_eq, A.identifiedSet_eq]

/-- Under exact parallel trends for every control, agreement is necessary
and sufficient for point identification. Naming a control ensures there is one.
Disagreement gives an empty set, so the point-identification test fails. -/
theorem isPointIdentified_zero_iff (c₀ : C) :
    MathEconLib.Identification.IsPointIdentified (A.admissible (fun _ ↦ 0))
        (observedSchedule D) A.att D.observed ↔
      ∀ c, A.contrast c = A.contrast c₀ := by
  unfold MathEconLib.Identification.IsPointIdentified
  simp only [A.identifiedSet_public_eq]
  have hmem (θ : ℝ) : θ ∈ band A.contrast (fun _ ↦ 0) ↔ ∀ c, A.contrast c = θ := by
    simp [band, abs_nonpos_iff, sub_eq_zero]
  constructor
  · rintro ⟨θ, hθ⟩
    have he := (hmem θ).mp (by rw [hθ]; exact Set.mem_singleton _)
    exact fun c ↦ (he c).trans (he c₀).symm
  · intro h
    refine ⟨A.contrast c₀, ?_⟩
    ext θ
    rw [hmem, Set.mem_singleton_iff]
    exact ⟨fun ha ↦ (ha c₀).symm, fun he c ↦ (h c).trans he.symm⟩

/-- The joint ATT and untreated target mean share one compatible schedule. Their
identified set is a line segment or its empty, singleton, or unbounded analogue. -/
theorem joint_identifiedSet_public_eq (δ : C → ℝ) :
    MathEconLib.Identification.identifiedSet (A.admissible δ)
      (observedSchedule D)
      (fun Y ↦ (A.att Y, mean D (some A.g) A.hg (Y none A.t))) D.observed =
    (fun θ ↦ (θ, A.post - θ)) '' band A.contrast δ := by
  ext p
  rw [MathEconLib.Identification.mem_identifiedSet]
  constructor
  · rintro ⟨Y, hY, hobs, rfl⟩
    have hcons := observedSchedule_eq_iff.mp hobs
    refine ⟨A.att Y, A.att_mem_band ⟨hcons, hY⟩, ?_⟩
    apply Prod.ext
    · rfl
    · have hatt := A.att_eq hcons
      dsimp
      linarith only [hatt]
  · rintro ⟨θ, hθ, rfl⟩
    have hmem : θ ∈ A.identifiedSet δ := by
      rw [A.identifiedSet_eq]
      exact hθ
    obtain ⟨Y, hY, hatt⟩ := hmem
    refine ⟨Y, hY.2, observedSchedule_eq_iff.mpr hY.1, ?_⟩
    apply Prod.ext
    · exact hatt
    · have heq := A.att_eq hY.1
      dsimp
      linarith only [hatt, heq]

end Design
end MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity
