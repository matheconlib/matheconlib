/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.ServiceCover
import Mathlib.Tactic.NormNum

/-!
# Backup coverage

One district requires two independent sites. The sites cost 3 and 5. At a price
of 5, the raw demand value is 10, but the cheap site contributes a correction of −2.
-/

namespace MathEconLibTest.ServiceCover

open MathEconLib.Optimization.ServiceCover

/-- Each site covers the district. -/
public def supply (_ : Unit) (_ : Bool) : ℤ := 1

/-- Opening cost in budget units. -/
public def charge (b : Bool) : ℤ := if b then 5 else 3

example (budget : ℤ) :
    (∃ t ∈ feasible supply (fun _ ↦ 2), cost charge t ≤ budget) ↔ 8 ≤ budget := by
  have hs : Finset.univ ∈ feasible supply (fun _ ↦ 2) := by
    intro i
    norm_num [service, supply, show (Finset.univ : Finset Bool) = {true, false} from by decide]
  have he : cost charge Finset.univ = bound supply charge (fun _ ↦ 2) (fun _ ↦ 5) := by
    apply tight_of_signs
    · intro i
      right
      norm_num [service, supply, show (Finset.univ : Finset Bool) = {true, false} from by decide]
    · intro j _
      cases j <;> norm_num [reduced, charge, supply]
    · simp
  rw [affordable_iff_of_tight supply charge _ _ _ (by intro i; decide) hs he, ← he]
  norm_num [cost, charge, show (Finset.univ : Finset Bool) = {true, false} from by decide]

-- Dropping the correction would falsely rule out a feasible budget of 8.
example : cost charge Finset.univ < ∑ _ : Unit, (5 : ℤ) * 2 := by
  norm_num [cost, charge, show (Finset.univ : Finset Bool) = {true, false} from by decide]

end MathEconLibTest.ServiceCover
