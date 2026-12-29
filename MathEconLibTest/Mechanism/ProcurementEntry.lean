/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-! Regressions for bidder entry and financing. -/

set_option linter.privateModule false

namespace ProcurementEntryTest

open MathEconLib.Mechanism.ProcurementEntry Finset

-- Lower spending need not mean lower winning rent.
example : price 9 10 1 = 9 ∧ price 9 10 1 - min 9 1 = 8 ∧ (10 : ℝ) - 9 = 1 := by
  norm_num [price]

-- Old peak ten drops to four. The other state now sets the reserve at nine.
private def baseline (w : Bool) (_ : Unit) : ℝ := if w then 10 else 9
private def entrant (w : Bool) (_ : Unit) : ℝ := if w then 4 else 11

private theorem peak_pair (p : Bool → Unit → ℝ) :
    peak p = max (p true ()) (p false ()) := by
  apply le_antisymm
  · apply sup'_le
    intro w _
    cases w <;> simp [draw]
  · simp [draw, peak]

example : peak baseline = 10 ∧ peak (after (fun _ _ ↦ 3) baseline entrant) = 9 := by
  norm_num [peak_pair, after, price, baseline, entrant]

-- Saving only away from the peak leaves worst-case financing unchanged.
example : peak (after (fun _ _ ↦ 3) baseline (fun w _ ↦ if w then 11 else 4)) = 10 := by
  norm_num [peak_pair, after, price, baseline]

end ProcurementEntryTest
