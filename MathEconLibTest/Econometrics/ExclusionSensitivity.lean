/-
Copyright (c) 2027 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Identification.DepartureBudget
public import MathEconLibExamples.Econometrics.BoundedExclusion
import Mathlib.Tactic.NormNum

/-!
# A second application of the same departure bounds

In the binary-instrument demand example, let the instrument contrast of the
structural residual reflect several bounded direct channels. No DiD module is
imported. The existing IV model handles both strong and zero first stages.
-/

@[expose] public section

open MathEconLib.Identification.DepartureBudget
open MathEconLib.Examples.Econometrics

namespace MathEconLibTest.Econometrics.ExclusionSensitivity

variable {I Ω : Type*} [Fintype I] [Fintype Ω]

/-- A structural residual must reproduce the contrast of one feasible channel vector.
The full box is permitted. No division by the first stage is needed here. -/
def slopes (D : BinaryInstrumentData Ω) (w r : I → ℝ) : Set ℝ :=
  {β | ∃ α U, D.IsLinearModel α β U ∧ D.contrast U ∈ bias w '' departures r}

/-- Reduce the multi-channel restriction to the existing scalar IV problem. -/
theorem slopes_eq (D : BinaryInstrumentData Ω) (w : I → ℝ) {r : I → ℝ}
    (hr : ∀ i, 0 ≤ r i) :
    slopes D w r = D.identifiedSlopes (total w r) := by
  unfold slopes BinaryInstrumentData.identifiedSlopes BinaryInstrumentData.MeanExclusionWithin
  rw [image_eq_Icc w hr]
  simp only [Set.mem_Icc, abs_le]

open BoundedExclusionExamples

/-- Opposite loadings and two half-unit allowances give a full unit in total.
The same checked market therefore admits precisely the slopes from −3 to −1. -/
theorem two_channels :
    slopes sample (fun i : Bool ↦ if i then 1 else -1) (fun _ ↦ 1/2) =
      Set.Icc (-3) (-1) := by
  rw [slopes_eq sample _ (by intro i; norm_num)]
  norm_num [total, Fintype.sum_bool, sample_identifiedSlopes_one]

/-- With zero first stage and total allowance two, every slope is admissible. -/
theorem flat_channels :
    slopes flatSample (fun i : Bool ↦ if i then 1 else -1) (fun _ ↦ 1) = Set.univ := by
  rw [slopes_eq flatSample _ (by intro i; norm_num)]
  norm_num [total, Fintype.sum_bool, flatSample_identifiedSlopes_two]

end MathEconLibTest.Econometrics.ExclusionSensitivity
