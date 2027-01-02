/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.ForMathlib.Optimization.QuadraticKnapsack
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Constrained equal awards for claims on an estate

An estate of size `5` must be divided among three claimants whose claims are `(1, 3, 4)`.
The constrained equal awards rule gives each claimant the smaller of their claim and a common
award level. Unpaid claims sum to `3`. The two largest claims determine the level
`(3 + 4 - 3) / 2 = 2`, giving `(1, 2, 2)` as the unique feasible minimizer of the sum
of squared awards.

## References

William Thomson (2003), *Axiomatic and game-theoretic analysis of bankruptcy and taxation
problems: a survey*, Mathematical Social Sciences 45 (3), 249–297.
<https://doi.org/10.1016/S0165-4896(02)00070-7>.
-/

@[expose] public section

namespace MathEconLib.ConstrainedEqualAwardsExample

open QuadraticKnapsack

/-- Claims of the three creditors. -/
def claims : Fin 3 → ℝ := ![1, 3, 4]

/-- Awards when the common award level is `2`. -/
def awards : Fin 3 → ℝ := ![1, 2, 2]

/-- The claims of size three and four form the active group. Their total less
the unpaid balance determines the common level. -/
theorem leastMultiplier_eq_two : leastMultiplier (fun _ ↦ 1) claims 5 = 2 := by
  have hB : (∑ i, claims i) - 5 = 3 := by norm_num [claims, Fin.sum_univ_three]
  have ha : WeightedShortfall.active (fun _ ↦ 1) claims 3 = {1, 2} := by
    ext i
    fin_cases i <;>
      norm_num [WeightedShortfall.active, WeightedShortfall.loss, claims, Fin.sum_univ_three]
  simp only [leastMultiplier, inv_one, one_mul, hB, ha]
  norm_num [WeightedShortfall.bound, claims]

/-- The constrained equal awards rule minimizes the squared awards among feasible divisions. -/
theorem awards_isOptimal : IsOptimal (fun _ ↦ 1) claims 5 awards := by
  have hc : ∀ k, 0 ≤ claims k := by
    intro k
    fin_cases k <;> norm_num [claims]
  obtain ⟨hμ, hsum⟩ := (isLeast_multiplier (fun _ ↦ one_pos) hc (X := 5)
    (by norm_num) (by norm_num [claims, Fin.sum_univ_three])).1
  have hclip : clipped (fun _ ↦ 1) claims (leastMultiplier (fun _ ↦ 1) claims 5) = awards := by
    rw [leastMultiplier_eq_two]
    ext k
    fin_cases k <;> norm_num [clipped_apply, claims, awards]
  rw [← hclip]
  exact isOptimal_clipped (fun _ ↦ one_pos) hc hμ hsum

/-- The constrained equal awards allocation is the only optimal division of this estate. -/
theorem eq_awards_of_isOptimal {v : Fin 3 → ℝ} (hv : IsOptimal (fun _ ↦ 1) claims 5 v) :
    v = awards := by
  have hc : ∀ k, 0 ≤ claims k := by
    intro k
    fin_cases k <;> norm_num [claims]
  obtain ⟨w, -, hw⟩ := existsUnique_isOptimal (fun _ ↦ one_pos) hc (X := 5)
    (by norm_num) (by norm_num [claims, Fin.sum_univ_three])
  exact (hw v hv).trans (hw awards awards_isOptimal).symm

end MathEconLib.ConstrainedEqualAwardsExample
