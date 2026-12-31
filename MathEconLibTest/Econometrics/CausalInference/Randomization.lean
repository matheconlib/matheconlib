/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.Econometrics.CausalInference.Randomization
import Mathlib.Tactic.NormNum

/-! # One treated unit, tied ranks, and heterogeneous effects -/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.CausalInference.Randomization

-- The assignment label is the only treated unit. All control outcomes vanish.
private def gain (i : Fin 3) : ℝ := i.val

example : FinDist.uniform.expect gain = 1 ∧
    FinDist.uniform.expect (fun i ↦ (gain i - 1) ^ 2) = 2 / 3 := by
  norm_num [FinDist.expect_uniform, Fintype.expect_eq_sum_div_card, Fin.sum_univ_succ, gain]

-- The two top assignments tie. Both must be counted.
example : tail FinDist.uniform (fun i : Fin 3 ↦ if i = 0 then 0 else 1) 1 = 2 / 3 := by
  unfold tail
  rw [Finset.sum_filter]
  norm_num [Fin.sum_univ_succ]

private def assigned (a i : Fin 3) : ℝ := if i = a then 1 else 0

-- The mean effect is one but subtracting it from the treated observation
-- does not reconstruct the zero baseline across assignments.
example : (∑ i, gain i) / 3 = 1 ∧
    impute assigned (fun a i ↦ gain i * assigned a i) 0 1 0 ≠
      impute assigned (fun a i ↦ gain i * assigned a i) 1 1 0 := by
  norm_num [impute, assigned, gain, Fin.sum_univ_succ]
