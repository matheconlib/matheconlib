/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib

/-!
# Potential-response compatibility

Check the shared interface through the public library import with instrument
assignment, adoption regimes and whole-population interventions.
The examples do not depend on any particular application model.
-/

set_option linter.privateModule false

open MathEconLib.CausalInference
open PotentialResponse

namespace PotentialResponseCompatibility

/-! ## IV: assignment and receipt are distinct -/

private def receipt : PotentialResponse Bool Bool Bool :=
  fun z complier ↦ z && complier

private def outcome : PotentialResponse Bool Bool Nat :=
  fun d complier ↦ if d then 2 else if complier then 0 else 3

-- The encouraged complier takes treatment; the encouraged never-taker does not.
example :
    select receipt (fun _ ↦ true) true = true ∧
      select (comp outcome receipt) (fun _ ↦ true) true = 2 ∧
      select receipt (fun _ ↦ true) false = false ∧
      select (comp outcome receipt) (fun _ ↦ true) false = 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## DiD: adoption dates can matter before receipt begins -/

private def currentTreatment (g : Option Nat) (t : Nat) : Bool :=
  match g with
  | none => false
  | some k => decide (k ≤ t)

private def panelOutcome : PotentialResponse (Option Nat) Unit (Nat → Nat) :=
  fun g _ t ↦ if g = some 2 ∧ t = 1 then 1 else 0

-- Current treatment agrees at date 1, but the two potential outcomes differ.
example :
    currentTreatment (some 2) 1 = false ∧ currentTreatment none 1 = false ∧
      select panelOutcome (fun _ ↦ some 2) () 1 = 1 ∧
      select panelOutcome (fun _ ↦ none) () 1 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

-- The recorded date-1 outcome agrees with the response at the realized cohort.
private def recordedAtOne : Unit → Nat :=
  fun _ ↦ 1

example :
    recordedAtOne = fun i ↦ select panelOutcome (fun _ ↦ some 2) i 1 := by
  have hcons (i : Unit) : recordedAtOne i = panelOutcome (some 2) i 1 := rfl
  funext i
  simpa only [select_apply] using hcons i

/-! ## Interference: choose one allocation per state -/

private def profileOutcome :
    PotentialResponse ((Bool → Bool) × (Bool → Bool)) Bool (Bool → Bool) :=
  fun (z, d) _ j ↦ z j || d (!j)

private def profileReceipt : PotentialResponse (Bool → Bool) Bool (Bool → Bool) :=
  fun z ω j ↦ z j && ω

private def assignment (ω : Bool) (j : Bool) : Bool :=
  ω && j

-- The response retains the whole assignment and induced treatment profile.
example (ω : Bool) :
    select (comp profileOutcome (fun z ω ↦ (z, profileReceipt z ω))) assignment ω =
      profileOutcome (assignment ω, profileReceipt (assignment ω) ω) ω :=
  congrFun (select_comp profileOutcome (fun z s ↦ (z, profileReceipt z s)) assignment) ω

-- In state true, the untreated unit false has outcome true due to unit true's receipt.
example :
    profileReceipt (assignment true) true false = false ∧
      select (comp profileOutcome (fun z ω ↦ (z, profileReceipt z ω))) assignment true false =
        true ∧
      select (comp profileOutcome (fun z ω ↦ (z, profileReceipt z ω))) assignment false false =
        false :=
  ⟨rfl, rfl, rfl⟩

end PotentialResponseCompatibility
