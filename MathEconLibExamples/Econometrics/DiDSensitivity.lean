/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityIdentification
public import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityInference
public import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityProjection

/-!
# Comparing several controls for the same group-time effect

`Design.identifiedSet_eq` constructs a sharp identified set under bounded differences
in counterfactual trends. `Design.compatible_iff` eliminates the treatment effect and
the unobserved outcomes from the compatibility test. `Design.boundedSet_eq` adds a known
interval of feasible outcomes. `Design.identifiedSet_public_eq` uses the shared
identification interface. `identifiedSet_with_trend_bounds` also applies to model
classes whose target is a distribution. Sampling may reuse target units.

The calendar does not identify a valid trend budget. The inference bound requires
sampling assumptions beyond a deterministic set of cohort means.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity

variable {C Ω Ξ : Type*} [Fintype Ω] {D : Panel Ω}
  [MeasurableSpace Ξ] {μ : Measure Ξ}

/-- A simultaneous error guarantee for the contrasts transfers directly to coverage
of the whole attainable set for every control-specific trend budget. The sampling
design is responsible for proving the joint error guarantee for its own radii. -/
theorem Design.public_failure_le_of_joint (A : Design D C)
    {X r : C → Ξ → ℝ} {ε : ℝ}
    (hjoint : μ.real {z | ∃ c, r c z < |X c z - A.contrast c|} ≤ ε) :
    μ.real {z | ∃ δ : C → ℝ, ¬ MathEconLib.Identification.identifiedSet
        (A.admissible δ) (observedSchedule D) A.att D.observed ⊆
      band (fun c ↦ X c z) (fun c ↦ δ c + r c z)} ≤ ε := by
  simp only [A.identifiedSet_public_eq]
  exact simultaneous_band_failure_le_of_joint hjoint

variable [Fintype C] [IsProbabilityMeasure μ]

/-- A simultaneous confidence region for every sensitivity specification on the
fixed control list. This bounds the outer probability of omitting any compatible
effect, even if the analyst inspects several budgets on the same sample. -/
theorem Design.simultaneous_failure_le (A : Design D C)
    {X : C → Ξ → ℝ} {v : C → ℝ≥0} {α : C → ℝ}
    (h : ∀ c, HasSubgaussianMGF (fun z ↦ X c z - A.contrast c) (v c) μ)
    (hα : ∀ c, 0 < α c) (hα' : ∀ c, α c < 1) :
    μ.real {z | ∃ δ : C → ℝ, ¬ A.identifiedSet δ ⊆
      band (fun c ↦ X c z) (fun c ↦ δ c + radius (v c) (α c))} ≤ ∑ c, α c := by
  simp only [A.identifiedSet_eq]
  exact simultaneous_band_failure_le h hα hα'

end MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity
