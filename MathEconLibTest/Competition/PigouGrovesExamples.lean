/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples.Competition.PigouGroves
import Mathlib.Tactic.NormNum

/-! # Two-firm emissions regression through the worked example -/

open MathEconLib.Mechanism MathEconLib.Examples.Competition.PigouGroves

example : DirectMechanism.IsDSIC E pivot := pivot_isDSIC

example : pivot.revenue highReport = 1 / 2 := pivot_charges.2.2

example : ¬ DirectMechanism.IsDSIC E rebated := rebate_not_isDSIC

example : rebated.revenue highReport = -(3 / 2) := rebate_deficit
