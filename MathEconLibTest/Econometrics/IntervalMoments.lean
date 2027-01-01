/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLibExamples.Econometrics.CHT.IntervalData
import MathEconLibExamples.Econometrics.CHT.IntervalRegression
import Mathlib.Tactic.NormNum

/-!
# Direction and boundary checks for interval moments

These checks use the applications directly. Inward endpoint errors matter for
covering a population interval. Outward errors have zero cost.
-/

open MathEconLib.Examples.Econometrics.CHT.IntervalData
open MathEconLib.Examples.Econometrics.CHT.IntervalRegression
open Set

-- The upper endpoint misses by two and the lower by one. Take the larger square.
example : sSup (criterion 1 2 '' Icc 0 4) = 4 := by
  rw [worst_eq _ _ _ _ (by norm_num) (by norm_num)]
  norm_num [max_def]

-- The sample bracket contains the population bracket.
example : sSup (criterion (-1) 5 '' Icc 0 4) = 0 := by
  rw [worst_eq _ _ _ _ (by norm_num) (by norm_num)]
  norm_num [max_def]

-- The two true endpoints coincide.
example : sSup (criterion 3 3 '' Icc 2 2) = 1 := by
  rw [worst_eq _ _ _ _ (by norm_num) (by norm_num)]
  norm_num [max_def]

-- A prediction of six exceeds the upper bound by one. The instrument doubles the gap.
example : reading (fun _ : Fin 1 => 3) 0 true
    (stack 1 5 (fun _ : Fin 1 => 2) (fun _ : Fin 1 => 2)) = 2 := by
  rw [reading_stack_upper]
  norm_num

example : reading (fun _ : Fin 1 => 3) 0 false
    (stack 1 5 (fun _ : Fin 1 => 2) (fun _ : Fin 1 => 2)) = -10 := by
  rw [reading_stack_lower]
  norm_num
