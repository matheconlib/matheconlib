/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.Welfare.FloodProtection
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Two equally likely depths, with interior and constrained optima -/

set_option linter.privateModule false

namespace MathEconLib.Welfare.FloodProtection.Tests

open MathEconLib.Probability

private noncomputable def depth (wet : Bool) : ℝ := if wet then 4 else 0

-- The same law, severity and quadratic cost apply in all three cases.
private theorem checkHeight {p B x : ℝ} (hx : x ∈ Set.Icc 0 B)
    (h : (x < B → 0 ≤ p + 2 * x - max (4 - x) 0) ∧
      (0 < x → p + 2 * x - max (4 - x) 0 ≤ 0)) :
    IsMinOn (cost FinDist.uniform depth (fun _ => 1) p 1) (Set.Icc 0 B) x := by
  apply (isMinOn_iff (d := FinDist.uniform) (depth := depth) (severity := fun _ => 1)
    (p := p) (k := 1) (fun _ => zero_le_one) zero_lt_one hx).mpr
  have hm : marginalCost FinDist.uniform depth (fun _ => 1) p 1 x =
      p + 2 * x - max (4 - x) 0 := by
    have hd : max (0 - x) 0 = 0 := max_eq_right (sub_nonpos.mpr hx.1)
    simp only [marginalCost, FinDist.expect_eq_sum, Fintype.sum_bool, FinDist.uniform_pmf,
      Fintype.card_bool, smul_eq_mul, depth, Bool.false_eq_true, ↓reduceIte, hd]
    norm_num
    ring
  rwa [hm]

example : IsMinOn (cost FinDist.uniform depth (fun _ => 1) 1 1) (Set.Icc 0 5) 1 :=
  checkHeight (by norm_num [Set.mem_Icc]) (by norm_num [max_def])

example : IsMinOn (cost FinDist.uniform depth (fun _ => 1) 1 1)
    (Set.Icc 0 (1 / 2)) (1 / 2) :=
  checkHeight (by norm_num [Set.mem_Icc]) (by norm_num [max_def])

example : IsMinOn (cost FinDist.uniform depth (fun _ => 1) 4 1) (Set.Icc 0 5) 0 :=
  checkHeight (by norm_num [Set.mem_Icc]) (by norm_num [max_def])

end MathEconLib.Welfare.FloodProtection.Tests
