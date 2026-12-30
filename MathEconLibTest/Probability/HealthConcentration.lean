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

-- The two profiles above both have a sharp radius of 1/12.
example :
    let pop : FinDist (Fin 3) := FinDist.uniform
    let b (i : Fin 3) := i.val / 2
    let h (i : Fin 3) : ℝ := if i.val = 0 then 1 else if i.val = 1 then 0 else 3
    concentration pop (refineBy b (-h)) h = 1 / 3 ∧
      concentration pop (refineBy b h) h = 1 / 2 := by
  intro pop b h
  have hm : 0 < pop.expect h := by
    norm_num [pop, h, FinDist.expect_eq_sum, FinDist.uniform_pmf, Fin.sum_univ_succ]
  have he := attained_bounds pop b h hm
  have hc : concentration pop b h = 5 / 12 := by
    norm_num [pop, b, h, concentration, mean_midrank, midrank, FinDist.expect_eq_sum,
      FinDist.uniform_pmf, Fin.sum_univ_succ]
  have hr : radius pop b h = 1 / 12 := by
    norm_num [pop, b, h, radius, spread, FinDist.expect_eq_sum, FinDist.uniform_pmf,
      Fin.sum_univ_succ]
  constructor <;> linarith [he.1, he.2]

end MathEconLibTest.HealthConcentration
