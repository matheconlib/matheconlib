/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.Welfare.SharedInfrastructure
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-! # A single line shared by two districts -/

set_option linter.privateModule false

namespace MathEconLib.Welfare.SharedInfrastructure.Tests

private def line : Unit → Finset Bool := fun _ => Finset.univ

example : charge line (fun _ => (12 : ℝ)) {false} false = 12 ∧
    charge line (fun _ => (12 : ℝ)) Finset.univ false = 6 ∧
    charge line (fun _ => (12 : ℝ)) Finset.univ true = 6 := by
  norm_num [charge, line, Fintype.sum_unique]

example : ∑ i : Bool, charge line (fun _ => (12 : ℝ)) Finset.univ i = 12 := by
  rw [budget_balance]
  norm_num [cost, line, Fintype.sum_unique]

-- With the same two users, a free line gives neither a charge nor strict savings.
example : charge line (fun _ => (0 : ℝ)) {false} false = 0 ∧
    charge line (fun _ => (0 : ℝ)) Finset.univ false = 0 := by
  simp [charge]

example : ¬ (∑ i ∈ ({false} : Finset Bool),
    charge line (fun _ => (0 : ℝ)) Finset.univ i) < cost line (fun _ => 0) {false} := by
  rw [bill_lt_cost_iff (users := line) (c := fun _ => (0 : ℝ))
    (fun _ => le_rfl) (Finset.subset_univ _)]
  simp

end MathEconLib.Welfare.SharedInfrastructure.Tests
