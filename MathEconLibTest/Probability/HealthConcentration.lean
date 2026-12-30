/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

import MathEconLibExamples.Probability.HealthConcentration

/-!
# Income banding can move concentration either way

Three equally weighted people, in increasing income order. Merging the lower two incomes
erases the difference between the two profiles but can either raise or lower concentration.
-/

open MathEconLib.Probability MathEconLib.Examples.Probability.HealthConcentration

namespace MathEconLibTest.HealthConcentration

example :
    let pop : FinDist (Fin 3) := FinDist.uniform
    let band (n : ℕ) := n / 2
    let h (i : Fin 3) : ℝ := if i.val = 0 then 1 else if i.val = 1 then 0 else 3
    concentration pop Fin.val h = 1 / 3 ∧
      concentration pop (band ∘ Fin.val) h = 5 / 12 := by
  norm_num [concentration, mean_midrank, midrank, FinDist.expect_eq_sum,
    FinDist.uniform_pmf, Fin.sum_univ_succ, Function.comp_def]

example :
    let pop : FinDist (Fin 3) := FinDist.uniform
    let band (n : ℕ) := n / 2
    let h (i : Fin 3) : ℝ := if i.val = 0 then 0 else if i.val = 1 then 1 else 3
    concentration pop Fin.val h = 1 / 2 ∧
      concentration pop (band ∘ Fin.val) h = 5 / 12 := by
  norm_num [concentration, mean_midrank, midrank, FinDist.expect_eq_sum,
    FinDist.uniform_pmf, Fin.sum_univ_succ, Function.comp_def]

end MathEconLibTest.HealthConcentration
