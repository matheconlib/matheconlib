/-
Copyright (c) 2026 Asem Abdelfattah. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asem Abdelfattah
-/
import MathEconLibExamples

/-! Regression check of the worked Niskanen example, imported through the examples umbrella. -/

open MathEconLib.PublicChoice.Niskanen MathEconLibExamples.PublicChoice.Niskanen

example : surplus 200 1 25 (3 / 4) 50 < surplus 200 1 25 (3 / 4) 140 :=
  figure5_monopoly_surplus_lt_bureau

#print axioms figure5_monopoly_surplus_lt_bureau
