/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples

/-!
# Annuity example pins

Compile-time checks of the worked example in `MathEconLibExamples.Decision.Annuity`, kept separate
from `MathEconLibTest.Decision.Annuity` so the public-import pins there import only `MathEconLib`.
-/

set_option linter.privateModule false

open MathEconLib.Decision.Annuity MathEconLib.Examples.Decision.Annuity

example (β : ℝ) :
    annuityUtility Real.log Real.log (fun _ => 0) β (1 / 2) 1 100 50 =
      bondUtility Real.log Real.log (fun _ => 0) β (1 / 2) 1 100 50 + β / 2 * Real.log 2 :=
  annuityUtility_log β

example {β : ℝ} (hβ : 0 < β) :
    bondUtility Real.log Real.log (fun _ => 0) β (1 / 2) 1 100 50 <
      annuityUtility Real.log Real.log (fun _ => 0) β (1 / 2) 1 100 50 :=
  bondUtility_lt_annuityUtility_log hβ
