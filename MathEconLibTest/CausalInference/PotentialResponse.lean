/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib

/-!
# Potential-response compatibility

Pin the shared interface through the public library import, and check its use
with instrument assignment, adoption regimes and whole-population interventions.
The examples do not depend on any particular application model.
-/

set_option linter.privateModule false

open MathEconLib.CausalInference
open PotentialResponse

namespace PotentialResponseCompatibility

section API

variable {R : Type*} {I : Type*} {V : Type*} {Z : Type*}

example : PotentialResponse R I V = (R → I → V) := rfl

example : PotentialResponse R I V → (I → R) → (I → V) :=
  @PotentialResponse.select R I V

example : PotentialResponse R I V → PotentialResponse Z I R → PotentialResponse Z I V :=
  @PotentialResponse.comp R I V Z

example (Y : PotentialResponse R I V) (a : I → R) (i : I) :
    select Y a i = Y (a i) i :=
  select_apply Y a i

example (Y : PotentialResponse R I V) (D : PotentialResponse Z I R) (z : Z) (i : I) :
    comp Y D z i = Y (D z i) i :=
  comp_apply Y D z i

example (Y : PotentialResponse R I V) (D : PotentialResponse Z I R) (z : I → Z) :
    select (comp Y D) z = select Y (select D z) :=
  select_comp Y D z

end API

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
