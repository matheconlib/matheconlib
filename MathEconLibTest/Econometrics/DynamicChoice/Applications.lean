/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLibExamples.Econometrics.DynamicChoice
import Mathlib.Tactic.NormNum

/-!
# Checks across the dynamic choice modules

The third repeated observation separates two specifications that agree at
two dates. A second example disintegrates a joint transition on the state and
binary shock. A third compares decision clocks with different waiting laws.
-/

set_option linter.privateModule false

noncomputable section

open MathEconLib.Probability
open MathEconLib.Examples.Econometrics.DynamicChoice

namespace DynamicChoiceCheck

-- The stationary one-lag fit gives 25/128. The type mixture gives 28/128.
example :
    let d := FinDist.uniform (α := Bool)
    let p := fun t : Bool => if t then (3 / 4 : ℝ) else 1 / 4
    d.expect (fun t => p t ^ 3) = 7 / 32 ∧
      History.marginal d p * History.afterA d p ^ 2 = 25 / 128 := by
  norm_num [History.marginal, History.afterA, History.repeatProb, FinDist.expect,
    FinDist.uniform_pmf, Fintype.sum_bool]

-- A fresh binary taste selects the high-utility action each period.
private def fresh : ShockModel Unit Bool Bool where
  menu _ := Finset.univ
  available _ := Finset.univ_nonempty
  flow _ _ := 0
  shock _ e a := if a = e then 1 else 0
  joint _ _ _ := FinDist.uniform
  row _ _ := FinDist.pure ()
  noise _ := FinDist.uniform
  discount := 1 / 2

private theorem independent : ConditionalIndependence fresh.joint fresh.row fresh.noise := by
  intro s e a t z
  cases t
  norm_num [fresh, FinDist.uniform_pmf, FinDist.pure_pmf]

example : ∃! w, fresh.full w = w :=
  fresh.existsUnique_full independent (by norm_num [fresh]) (by norm_num [fresh])

-- The same discounted continuation and the same flow weight are both 1/2.
example : Clock.deterministicDiscount 1 (Real.log 2) = 1 / 2 ∧
    Clock.deterministicFlow 1 (Real.log 2) = 1 / 2 ∧
    Clock.exponentialContinuation 1 1 = 1 / 2 ∧ Clock.exponentialFlow 1 1 = 1 / 2 := by
  have hd : Clock.deterministicDiscount 1 (Real.log 2) = 1 / 2 := by
    rw [Clock.deterministicDiscount, neg_mul, one_mul, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  have h : (0 : ℝ) < 1 + 1 := by norm_num
  rw [Clock.deterministicFlow_eq zero_lt_one (Real.log_pos (by norm_num)).le,
    hd, Clock.exponentialContinuation_eq h, Clock.exponentialFlow_eq h]
  norm_num

end DynamicChoiceCheck
