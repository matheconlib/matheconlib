/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.ForMathlib.Optimization.QuadraticKnapsack
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Constrained equal awards for claims on an estate

An estate of size `5` must be divided among three claimants whose claims are `(1, 3, 4)`.
The constrained equal awards rule gives each claimant the smaller of their claim and a common
award level. At level `2`, this yields `(1, 2, 2)`, the unique feasible minimizer of the sum of
squared awards.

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

/-- The constrained equal awards rule minimizes the squared awards among feasible divisions. -/
theorem awards_isOptimal : IsOptimal (fun _ ↦ 1) claims 5 awards := by
  have hclip : clipped (fun _ ↦ 1) claims 2 = awards := by
    ext k
    fin_cases k <;> norm_num [clipped_apply, claims, awards]
  rw [← hclip]
  refine isOptimal_clipped (fun _ ↦ one_pos) (fun k ↦ ?_) (by norm_num) ?_
  · fin_cases k <;> norm_num [claims]
  · rw [hclip]
    norm_num [awards, Fin.sum_univ_three]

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
