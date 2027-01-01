/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

import MathEconLibExamples.Econometrics.ChangesInChanges

/-!
# Compatibility pins for changes-in-changes

Compile-time checks of the public statements of
`MathEconLibExamples.Econometrics.ChangesInChanges`. Each pin fixes a declaration's type, so an
accidental change to a hypothesis or conclusion fails the build.
-/

-- This module only contains `example`s, which are never public.
set_option linter.privateModule false

open MathEconLib.Identification MeasureTheory Set
open MathEconLib.Examples.Econometrics.ChangesInChanges

namespace EconometricsCompatibility

variable {m : Model} {p : Cells} {μ ν : Measure ℝ}

/-! ### Identification -/

example (hm : m ∈ monotoneModels) (y : ℝ) :
    ∃ B, IsLowerSet B ∧ (cells m).controlPre B = (cells m).controlPost (Iic y) ∧
      (cells m).treatedPre B = counterfactual m (Iic y) :=
  exists_isLowerSet hm y

example (hp : ∃ m ∈ monotoneModels, cells m = p)
    (h : IntervalAbsolutelyContinuous p.treatedPre p.controlPre) :
    IsPointIdentified monotoneModels cells counterfactual p :=
  isPointIdentified_counterfactual hp h

example (hm : m ∈ monotoneModels)
    (h : IntervalAbsolutelyContinuous (cells m).treatedPre (cells m).controlPre) (y : ℝ) :
    counterfactual m (Iic y) =
      (cells m).treatedPre {x | (cells m).controlPre (Iic x) ≤ (cells m).controlPost (Iic y)} :=
  counterfactual_Iic hm h y

/-! ### The condition on intervals -/

example : IntervalAbsolutelyContinuous ν μ ↔ ∀ s : Set ℝ, s.OrdConnected → μ s = 0 → ν s = 0 :=
  Iff.rfl

example (h : ν ≪ μ) : IntervalAbsolutelyContinuous ν μ :=
  h.intervalAbsolutelyContinuous

example [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IntervalAbsolutelyContinuous ν μ ↔
      ∀ g h : ℝ → ℝ, Monotone g → Monotone h → μ.map g = μ.map h → ν.map g = ν.map h :=
  intervalAbsolutelyContinuous_iff_forall_map_eq

/-! ### Examples -/

example : identifiedSet monotoneModels cells counterfactual unequalGrowth =
    {twoPoint (1 / 4) (3 / 4) 1 3} :=
  unequalGrowth_identified

example : ∫ x, x ∂twoPoint (1 / 4) (3 / 4) 1 3 = 5 / 2 ∧
    ∫ x, x ∂unequalGrowth.treatedPre +
      (∫ x, x ∂unequalGrowth.controlPost - ∫ x, x ∂unequalGrowth.controlPre) = 9 / 4 :=
  unequalGrowth_means

example : ¬ IntervalAbsolutelyContinuous gap.treatedPre gap.controlPre ∧
    identifiedSet monotoneModels cells counterfactual gap = {Measure.dirac 0} :=
  gap_identified

example :
    Measure.dirac (-1) ∈ identifiedSet monotoneModels cells counterfactual persistentGap ∧
      Measure.dirac 1 ∈ identifiedSet monotoneModels cells counterfactual persistentGap ∧
      ¬ IsPointIdentified monotoneModels cells counterfactual persistentGap :=
  persistentGap_not_identified

end EconometricsCompatibility
