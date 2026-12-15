/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLibExamples.Macroeconomics.GalorWeil.ReturnResult

/-!
# Checking the dates of reversal and the household optimum

The tests use the public interface of the example module directly.
-/

-- Private regression tests only.
set_option linter.privateModule false

open MathEconLibExamples.Macroeconomics.GalorWeil

namespace MathEconLibTest.Macroeconomics.GalorWeil.Trajectory

open Historical

example (t : ℕ) : AtMalthusianCorner P (history t) ↔ t ≤ 2 ∨ t = 5 :=
  corner_calendar t

example (t : ℕ) : P.c < consumption P (history t) ↔ t = 4 ∨ 9 ≤ t :=
  consumption_calendar t

/-- The temporary return is distinct from landing at a conditional steady state. -/
example : AboveBoth P (history 4) ∧ AtMalthusianCorner P (history 5) ∧
    ¬ conditionalFixed P (history 5) ∧ ModernGrowth P history :=
  ⟨past_frontier, back, not_stationary, modern⟩

example (t : ℕ) {w : ℝ} (hw : 0 < w) :
    P.family.IsChoice (z P (history t)) w (fun e => P.h e (rate P (history t)))
      (births P (history t)) (school P (history t)) :=
  household_path t hw

end MathEconLibTest.Macroeconomics.GalorWeil.Trajectory
