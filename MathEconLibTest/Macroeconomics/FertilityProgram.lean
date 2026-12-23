/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLibExamples
import Mathlib.Tactic.NormNum

/-!
# Fixed-schooling fertility program tests

The examples umbrella exposes both the exact solution characterization and weak
income monotonicity. The household spends one-half unit of time per child.
-/

-- The example's fixtures and checks are local to this module.
set_option linter.privateModule false

namespace MathEconLib.Examples.Macroeconomics.GalorWeil.FertilityProgram

open MathEconLibExamples.Macroeconomics.GalorWeil (Fertility Parent.childTime)

private noncomputable def household : Fertility := ⟨1 / 2, 1, 1 / 2⟩

private theorem regular : household.Regular := by norm_num [household, Fertility.Regular]

/-- At every positive return per child, the solution goes from absent to zero,
then to one-half child with a binding floor and one child above the cutoff. -/
example {b : ℝ} (hb : 0 < b) (n : ℝ) :
    n ∉ (program household (1 / 2) b).solutions ∧
    (n ∈ (program household 1 b).solutions ↔ n = 0) ∧
    (n ∈ (program household (4 / 3) b).solutions ↔ n = 1 / 2) ∧
    (n ∈ (program household 3 b).solutions ↔ n = 1) := by
  have h (z : ℝ) (hz : 0 < z) :
      n ∈ (program household z b).solutions ↔ household.c ≤ z ∧ n = household.quantity z :=
    mem_solutions_iff regular hz hb
  rw [h _ (by norm_num), h _ (by norm_num), h _ (by norm_num), h _ (by norm_num)]
  norm_num [household, Fertility.quantity, childTime]

example : household.quantity (4 / 3) ≤ household.quantity 3 :=
  monotoneOn_quantity regular (by norm_num [household]) (by norm_num [household]) (by norm_num)

end MathEconLib.Examples.Macroeconomics.GalorWeil.FertilityProgram
