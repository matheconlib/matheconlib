/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ComparativeStatics.ReversibleProtection

/-!
# A reversal right changes the investment decision

One of two firms will be hit. Only prepared projects can finish after the
report. Preparing both costs twelve, and finishing one costs five. Immediate
installation at both firms costs sixteen. Reusing the abandoned preparation
can offset at most five, even though it releases six units.
-/

namespace MathEconLibTest.ReversibleProtectionExamples

open MathEconLib.ComparativeStatics.IndustrialResilience

/-- Two mutually exclusive direct shocks with alternative recovery contracts. -/
@[expose] public def pair (cash reuse charge : ℤ) : ReversibleProtection Bool Bool ℤ where
  plan := {
    base := {
      exposed := fun _ => ∅
      current := ∅
      essential := .univ
      forecast := fun w => {{w}}
      duration := fun _ _ => 2
      deadline := fun _ => 1
      initial := fun _ => 8
      quote := fun _ _ => 8
      discount := fun _ => 1 }
    fee := fun _ => 6
    remaining := fun _ _ => 1
    finish := fun _ _ => 5 }
  salvage := fun _ _ => cash
  transfer := fun _ _ => reuse
  penalty := fun _ _ => charge

example : (pair 3 6 1).sunk id 0 = 16 := by decide +kernel
example : (pair 3 6 1).plan.cost id 0 .univ = 17 := by decide +kernel
example : (pair 3 6 1).reversible id 0 = 13 := by decide +kernel
example : (pair 3 0 1).premium id 0 = 1 := by decide +kernel
example : (pair 3 6 1).premium id 0 = 3 := by decide +kernel
example : (pair 3 6 1).premium (fun _ => ()) 0 = 0 := by decide +kernel
example : (pair 3 6 6).premium id 0 = 0 := by
  apply ReversibleProtection.premium_eq_zero
  decide +kernel

-- Recovering the same project twice is infeasible.
example : (fun _ => ({true}, {true})) ∉ ReversibleProtection.routes id
    (Finset.univ : Finset Bool) (∅, fun _ : Bool => {false}) := by decide +kernel

-- Different releases cannot be ordered on identical reports.
example : (fun w => (if w then {true} else ∅, ∅)) ∉
    ReversibleProtection.routes (fun _ => ()) (Finset.univ : Finset Bool)
      (∅, fun _ : Bool => {false}) := by decide +kernel

end MathEconLibTest.ReversibleProtectionExamples
