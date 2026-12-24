/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples

/-!
# Compatibility pins for the local average treatment effect

Compile-time checks of the public statements of `MathEconLibExamples.Econometrics.LATE`, reached
only through the documented examples umbrella `MathEconLibExamples`, so a missing export or public
dependency fails the build. Each pin fixes a declaration's type, so an accidental change to a
hypothesis or conclusion fails the build. The final pins recompute the checked populations' Wald
ratios and the zero-complier regression. This module contains only `example`s and belongs to
`MathEconLibTest`.
-/

-- This module only contains `example`s, which are never public.
set_option linter.privateModule false

open MathEconLib.CausalInference (PotentialResponse)
open MathEconLib.Probability MathEconLib.Examples.Econometrics

namespace EconometricsCompatibility

/-! ### The Imbens–Angrist theorem -/

section LATE

variable {Ω : Type*} [Fintype Ω] (M : BinaryIVPotentialOutcomes Ω)

example : M.toBinaryInstrumentData.regressor =
    fun ω ↦ BinaryIVPotentialOutcomes.boolIndicator (M.observedTreatment ω) :=
  rfl

example : M.toBinaryInstrumentData.outcome = M.observedOutcome :=
  rfl

example : M.observedTreatment = PotentialResponse.select M.potentialTreatment M.instrument :=
  rfl

example : M.observedOutcome =
    PotentialResponse.select (PotentialResponse.comp M.potentialOutcome M.potentialTreatment)
      M.instrument :=
  M.observedOutcome_eq_select_comp

open scoped Classical in
example : M.InstrumentIndependent ↔
    ∀ A : Set ((Bool → Bool) × (Bool → ℝ)),
      (M.law.conditionalOn {ω | M.instrument ω = true} (M.probEvent_pos true)).probEvent
          {ω | M.profile ω ∈ A} =
        (M.law.conditionalOn {ω | M.instrument ω = false} (M.probEvent_pos false)).probEvent
          {ω | M.profile ω ∈ A} :=
  M.instrumentIndependent_iff_probEvent_eq

example (hind : M.InstrumentIndependent) (hmono : M.NoDefiers) :
    M.toBinaryInstrumentData.firstStage = M.law.probEvent M.compliers :=
  M.firstStage_eq_probEvent_compliers hind hmono

example (hind : M.InstrumentIndependent) (hmono : M.NoDefiers)
    (hC : 0 < M.law.probEvent M.compliers) :
    M.toBinaryInstrumentData.waldRatio = M.late hC :=
  M.waldRatio_eq_late hind hmono hC

example (hind : M.InstrumentIndependent) (hmono : M.NoDefiers) :
    M.toBinaryInstrumentData.firstStage ≠ 0 ↔ 0 < M.law.probEvent M.compliers :=
  M.firstStage_ne_zero_iff hind hmono

example (hind : M.InstrumentIndependent) (hmono : M.NoDefiers)
    (hC : 0 < M.law.probEvent M.compliers) {β : ℝ}
    (hβ : ∀ ω ∈ M.compliers, M.potentialOutcome true ω - M.potentialOutcome false ω = β) :
    M.toBinaryInstrumentData.waldRatio = β :=
  M.waldRatio_eq_of_constant_effect hind hmono hC hβ

end LATE

/-! ### Randomized instruments -/

example (T : Type*) [Fintype T] [Nonempty T] (treat : Bool → T → Bool)
    (out : Bool → T → ℝ) :
    (BinaryIVPotentialOutcomes.randomized T treat out).InstrumentIndependent :=
  BinaryIVPotentialOutcomes.randomized_instrumentIndependent treat out

/-! ### Checked applications -/

example : LATEExamples.population.NoDefiers :=
  LATEExamples.population_noDefiers

example : LATEExamples.population.toBinaryInstrumentData.waldRatio = 2 :=
  LATEExamples.population_waldRatio

example :
    LATEExamples.population.law.expect (fun ω ↦ LATEExamples.population.potentialOutcome true ω -
      LATEExamples.population.potentialOutcome false ω) = 1 :=
  LATEExamples.population_averageEffect

example (ω : Bool × Fin 3) :
    LATEExamples.defierPopulation.potentialOutcome false ω <
      LATEExamples.defierPopulation.potentialOutcome true ω :=
  LATEExamples.defierPopulation_effect_pos ω

example : LATEExamples.defierPopulation.toBinaryInstrumentData.waldRatio = -1 :=
  LATEExamples.defierPopulation_waldRatio

example : ¬ LATEExamples.defierPopulation.NoDefiers :=
  LATEExamples.not_defierPopulation_noDefiers

example : LATEExamples.noComplierPopulation.toBinaryInstrumentData.firstStage = 0 :=
  LATEExamples.noComplierPopulation_firstStage

example :
    ¬ 0 < LATEExamples.noComplierPopulation.law.probEvent
      LATEExamples.noComplierPopulation.compliers :=
  LATEExamples.not_noComplierPopulation_probEvent_compliers_pos

end EconometricsCompatibility
