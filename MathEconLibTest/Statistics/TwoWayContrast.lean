/-
Copyright (c) 2027 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

import MathEconLib.Statistics.TwoWayContrast
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Two-way contrasts and 2×2 comparisons

With a common reference date and a group observed at every date, two-way contrasts are weighted sums
of 2×2 comparisons. A six-cell cycle shows that this fails when more cells are missing.
-/

set_option linter.privateModule false

open MathEconLib.Statistics

namespace TwoWayContrastTest

/-- Every two-way contrast is a weighted sum of 2×2 comparisons with one reference group `c` and one
reference date `b`. This uses the outcomes of `c` at every date and of every group at `b`. -/
theorem sum_mul_eq_sum_twoByTwo {G T : Type*} [Fintype G] [Fintype T] {a : G → T → ℝ}
    (ha : IsTwoWayContrast a) (m : G → T → ℝ) (c : G) (b : T) :
    ∑ g, ∑ t, a g t * m g t =
      ∑ g, ∑ t, a g t * ((m g t - m g b) - (m c t - m c b)) :=
  ha.sum_smul_congr (fun g ↦ m g b) (fun t ↦ m c t - m c b) fun g t _ ↦ by ring

/-- Three workers and three firms, where worker `i` is seen at firms `i` and `i + 1` only. -/
def ring (i j : Fin 3) : ℝ := if j = i then 1 else if j = i + 1 then -1 else 0

/-- The ring has a two-way contrast with weight on all six observed cells. -/
theorem isTwoWayContrast_ring : IsTwoWayContrast ring where
  sum_date i := by fin_cases i <;> simp [ring, Fin.sum_univ_three]
  sum_group j := by fin_cases j <;> simp [ring, Fin.sum_univ_three]

/-- No 2×2 comparison has all four of its cells in the ring. -/
theorem not_twoByTwo_ring : ¬ ∃ i i' j j' : Fin 3, i ≠ i' ∧ j ≠ j' ∧
    (j = i ∨ j = i + 1) ∧ (j' = i ∨ j' = i + 1) ∧ (j = i' ∨ j = i' + 1) ∧
      (j' = i' ∨ j' = i' + 1) := by
  decide

end TwoWayContrastTest
