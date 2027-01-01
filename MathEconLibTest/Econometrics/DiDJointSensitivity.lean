/-
Copyright (c) 2027 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.StaggeredDiD.JointControls
import Mathlib.Tactic.NormNum

/-!
# When does a positive DiD survive joint departures?

These constructed population cells test the frontier and sharpness at fixed data.
-/

@[expose] public section

open MathEconLib.Identification
open MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity
open MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity.Joint

namespace MathEconLibTest.Econometrics.DiDJointSensitivity

noncomputable section

/-- The target changes from zero to one. The comparison stays at zero. -/
def data : Cells Unit := ⟨0, 1, fun _ ↦ 0, fun _ ↦ 0⟩

/-- Each one-at-a-time sensitivity exercise preserves strict positivity. -/
theorem separate :
    Above (identify (single (box (3/5) 0 0)) Effect.att data) 0 ∧
    Above (identify (single (box 0 0 (3/5))) Effect.att data) 0 := by
  constructor <;> rw [box_frontier data 0 (by norm_num) (by norm_num) (by norm_num)] <;>
    norm_num [Cells.contrast, data]

/-- Exactly the same two allowances together include a negative effect. -/
theorem joint_range :
    identify (single (box (3/5) 0 (3/5))) Effect.att data = Set.Icc (-(1/5)) (11/5) := by
  rw [att_box data (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Cells.contrast, data]

/-- Verify the adverse endpoint with an explicit common reference table. -/
theorem adverse_witness :
    let u : Cells Unit := ⟨0, 6/5, fun _ ↦ 0, fun _ ↦ 3/5⟩
    departures data u () = ⟨3/5, 0, -(3/5)⟩ ∧ data.targetPost - u.targetPost = -(1/5) := by
  dsimp [departures, Cells.contrast, data]
  constructor
  · congr 1 <;> norm_num
  · norm_num

/-- Equality at the threshold permits zero and defeats strict positivity. -/
theorem zero_attained : 0 ∈ identify (single (box (1/2) 0 (1/2))) Effect.att data := by
  rw [att_box data (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Set.mem_Icc, data, Cells.contrast]

/-- Comparable trend and effect changes can offset one another exactly. -/
theorem cancellation :
    identify (single (linked (3/5) 0 (3/5) 0)) Effect.att data = {1} := by
  rw [att_linked data (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Cells.contrast, data, min_def]

/-- A restriction on co-movement alone can carry the sign. -/
theorem link_carries_sign :
    Above (identify (single (linked (3/5) 0 (3/5) (4/5))) Effect.att data) 0 ∧
    ¬ Above (identify (single (box (3/5) 0 (3/5))) Effect.att data) 0 := by
  rw [link_pivotal_iff data 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [data, Cells.contrast]

/-- A common primitive enters both departures. Even arbitrarily large allowances
for that primitive do not move the effect. -/
theorem common_driver (R : ℝ) (hR : 0 ≤ R) :
    identify (single ((fun z : Unit → ℝ ↦ (⟨z (), 0, z ()⟩ : Departure)) ''
      DepartureBudget.departures (fun _ ↦ R))) Effect.att data = {1} := by
  rw [att_drivers data _ (fun _ ↦ 0) (by intro z; simp [Departure.bias, DepartureBudget.bias])
    (fun _ ↦ hR)]
  norm_num [data, Cells.contrast, DepartureBudget.total]

/-- Both restrictions are pivotal in the joint reversal exercise. -/
theorem both_pivotal (j : Bool) :
    let f : (Bool → ℝ) → Departure := fun z ↦ ⟨z false, 0, z true⟩
    let r : Bool → ℝ := fun _ ↦ 3/5
    Above (identify (single (f '' DepartureBudget.departures (DepartureBudget.exactAt r j)))
      Effect.att data) 0 ∧
      ¬ Above (identify (single (f '' DepartureBudget.departures r)) Effect.att data) 0 := by
  intro f r
  let w : Bool → ℝ := fun i ↦ if i then -1 else 1
  have hf : ∀ z, (f z).bias = DepartureBudget.bias w z := by
    intro z
    simp [f, w, Departure.bias, DepartureBudget.bias, sub_eq_add_neg, add_comm]
  rw [driver_pivotal_iff data f w hf (by intro i; norm_num [r]) 0 j]
  cases j <;> norm_num [data, Cells.contrast, DepartureBudget.total, w, r, Fintype.sum_bool]

/-- A joint restriction can have holes. Filling the interval would add a spurious zero. -/
theorem disconnected :
    0 ∉ identify (single ({⟨0, 0, 0⟩, ⟨2, 0, 0⟩} : Set Departure)) Effect.att data := by
  rw [single_att]
  norm_num [data, Cells.contrast, Departure.bias, Set.image_insert_eq]

/-- The DiDs are one and three. Different target baseline effects cannot be
assigned to the two comparisons. -/
def conflicting : Cells Bool := ⟨0, 1, fun _ ↦ 0, fun i ↦ if i then -2 else 0⟩

theorem no_common_fit (a : ℝ) (ha : 0 ≤ a) :
    ¬ (identify (multi (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) a)
      Effect.att conflicting).Nonempty := by
  rw [multi_nonempty conflicting (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) ha, band_nonempty_iff]
  intro h
  have hb := h true false
  norm_num [conflicting, Cells.contrast, radius] at hb

/-- At allowance one per control the two compatible bands just meet. A shared
baseline allowance of one half leaves a positive ATT for the whole resulting band. -/
theorem touching_bands :
    Above (identify (multi (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (1/2))
      Effect.att conflicting) 0 := by
  rw [multi_witness_iff conflicting 0 (fun _ ↦ by norm_num) (fun _ ↦ le_rfl) (by norm_num)]
  constructor
  · intro i j
    cases i <;> cases j <;> norm_num [conflicting, Cells.contrast, radius]
  · exact ⟨true, by norm_num [conflicting, Cells.contrast, radius]⟩

end

end MathEconLibTest.Econometrics.DiDJointSensitivity
