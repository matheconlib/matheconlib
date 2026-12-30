/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

public import MathEconLibExamples.Choice.ProductionLot
import MathEconLib.Optimization.FiniteInterval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Certifying an approximately optimal production lot

For nonnegative setup expenditure, the saving from increasing a positive lot size by one
is nonincreasing in the lot size. Sven Hardy Benson's `cost_gap` identity expresses this
one-step saving as `a / (n * (n + 1)) - b` at size `n`.

Bounds on how much each feasible neighbor can save therefore limit the possible savings
from switching to any feasible lot size.
-/

@[expose] public section

namespace MathEconLib.Examples.Choice.ProductionLot

variable {a b L U : ℝ} {lo hi q r : ℕ}

private theorem neg_cost_succ_sub {n : ℕ} (hn : 0 < n) :
    -cost a b (n + 1) - -cost a b n = a / ((n : ℝ) * ((n : ℝ) + 1)) - b := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hprod : 0 < (n : ℝ) * ((n : ℝ) + 1) := mul_pos hn' (add_pos hn' zero_lt_one)
  rw [div_sub' hprod.ne', eq_div_iff hprod.ne']
  have hgap := cost_gap (q := n) (r := n + 1) a b hn (Nat.succ_pos n)
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_mul] at hgap
  calc
    _ = -((cost a b (n + 1) - cost a b n) * ((n : ℝ) * ((n : ℝ) + 1))) := by ring
    _ = _ := by rw [hgap]; ring

private theorem antitoneOn_neg_cost_step (hl : 0 < lo) (ha : 0 ≤ a) :
    AntitoneOn (fun n ↦ -cost a b (n + 1) - -cost a b n) (Set.Ico lo hi) := by
  intro i hi' j hj hij
  change -cost a b (j + 1) - -cost a b j ≤ -cost a b (i + 1) - -cost a b i
  rw [neg_cost_succ_sub (hl.trans_le hj.1), neg_cost_succ_sub (hl.trans_le hi'.1)]
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (hl.trans_le hi'.1)
  have hij' : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
  have hprod : (i : ℝ) * ((i : ℝ) + 1) ≤ (j : ℝ) * ((j : ℝ) + 1) :=
    mul_le_mul_of_nonneg' hij' (add_le_add_left hij' 1)
      (add_nonneg hi_pos.le zero_le_one) (Nat.cast_nonneg j)
  exact sub_le_sub_right
    (div_le_div_of_nonneg_left ha (mul_pos hi_pos (add_pos hi_pos zero_lt_one)) hprod) b

/-- The saving from switching to any feasible integer lot is at most the distance to that lot
times the corresponding bound on a neighboring saving. A neighbor is checked only when feasible,
and a signed bound can certify an increase in cost in that direction. -/
theorem cost_sub_le_mul_neighbor_savings (hl : 0 < lo) (ha : 0 ≤ a) (hq : q ∈ Set.Icc lo hi)
    (hdown : lo < q → cost a b q - cost a b (q - 1) ≤ L)
    (hup : q < hi → cost a b q - cost a b (q + 1) ≤ U) (hr : r ∈ Set.Icc lo hi) :
    cost a b q - cost a b r ≤ ((q - r : ℕ) : ℝ) * L + ((r - q : ℕ) : ℝ) * U := by
  have hleft : lo < q → -cost a b (q - 1) - -cost a b q ≤ L := by
    simpa only [neg_sub_neg] using hdown
  have hright : q < hi → -cost a b (q + 1) - -cost a b q ≤ U := by
    simpa only [neg_sub_neg] using hup
  simpa only [nsmul_eq_mul, neg_sub_neg] using
    MathEconLib.Optimization.sub_le_nsmul_neighbor_gains_of_antitoneOn (f := fun n ↦ -cost a b n)
      (antitoneOn_neg_cost_step hl ha) hq hleft hright hr

/- From size 6, each step towards size 4 can save at most 1/3, and each step towards size 8
increases cost by at least 1/2. -/
example {r : ℕ} (hr : r ∈ Set.Icc 4 8) :
    cost 20 1 6 - cost 20 1 r ≤ ((6 - r : ℕ) : ℝ) * (1 / 3) +
      ((r - 6 : ℕ) : ℝ) * (-1 / 2) := by
  refine cost_sub_le_mul_neighbor_savings (by decide) (by norm_num) (by decide) ?_ ?_ hr
  · intro _
    norm_num [cost]
  · intro _
    norm_num [cost]

end MathEconLib.Examples.Choice.ProductionLot
