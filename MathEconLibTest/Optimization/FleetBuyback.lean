/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib

/-!
# FleetBuyback public API and application
-/

public section

open MathEconLib.Optimization.FleetBuyback

namespace MathEconLibTest.Optimization.FleetBuyback

open MathEconLib.Choice

variable {X : Type*} {S : Set X} {u k : X → ℝ} {r : X} {b c t : ℝ}

example (hr : r ∈ S) (hz : k r = 0) (hk : ∀ x ∈ S, x ≠ r → 0 < k x) :
    r ∈ ChoiceFunction.ofValue (fun x ↦ u x - b * k x) S ↔
      ∀ x ∈ S, x ≠ r → (u x - u r) / k x ≤ b :=
  retirement_iff hr hz hk u b

example (hr : r ∈ S) (hz : k r = 0) (hk : ∀ x ∈ S, x ≠ r → 0 < k x)
    (ht : IsLUB ((fun x ↦ (u x - u r) / k x) '' (S \ {r})) t) :
    r ∈ ChoiceFunction.ofValue (fun x ↦ u x - b * k x) S ↔ t ≤ b :=
  retirement_threshold hr hz hk ht b

example (hr : r ∈ S) (hz : k r = 0) (hk : ∀ x ∈ S, x ≠ r → 0 < k x)
    (ht : IsLUB ((fun x ↦ (u x - u r) / k x) '' (S \ {r})) t) :
    ChoiceFunction.ofValue (fun x ↦ u x - b * k x) S = {r} ↔
      t ≤ b ∧ b ∉ (fun x ↦ (u x - u r) / k x) '' (S \ {r}) :=
  unique_retirement_iff hr hz hk ht b

example {x y : X} (hbc : b < c)
    (hx : x ∈ ChoiceFunction.ofValue (fun z ↦ u z - b * k z) S)
    (hy : y ∈ ChoiceFunction.ofValue (fun z ↦ u z - c * k z) S) : k y ≤ k x :=
  retained_antitone hbc hx hy

def earn (x : Bool) : ℝ := if x then 6 else 0
def retainedUnits (x : Bool) : ℝ := if x then 2 else 0

example (b : ℝ) (hb : 3 ≤ b) :
    true ∈ ChoiceFunction.ofValue (fun x ↦ earn x - b * retainedUnits x) Set.univ ↔ b = 3 := by
  have h : false ∈ ChoiceFunction.ofValue (fun x ↦ earn x - b * retainedUnits x) Set.univ := by
    apply (retirement_iff (Set.mem_univ false) (show retainedUnits false = 0 from rfl) ?_ earn b).2
    · intro x _ hx
      cases x
      · exact (hx rfl).elim
      · norm_num [earn, retainedUnits]
        exact hb
    · intro x _ hx
      cases x
      · exact (hx rfl).elim
      · norm_num [retainedUnits]
  rw [active_iff_eq (Set.mem_univ true) (show 0 < retainedUnits true by norm_num [retainedUnits])
    (show retainedUnits false = 0 from rfl) h]
  norm_num [earn, retainedUnits, eq_comm]

end MathEconLibTest.Optimization.FleetBuyback
