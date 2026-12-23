/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib
import MathEconLibExamples.Probability.EmploymentFlows

/-!
# Sharp mixture stability through the public import

The two employment rows give a tight bound for every initial employment-share gap.
-/

set_option linter.privateModule false

namespace MathEconLib.Probability.FinDist
open scoped BigOperators
open MathEconLib.Examples.Probability.EmploymentFlows (row row_pmf_zero row_pmf_one)

/-- The transition with employment probabilities 9/10 and 2/5 has exact coefficient 1/2. -/
example : IsLeast {C : ℝ | 0 ≤ C ∧ ∀ μ ν : FinDist (Fin 2),
    (∑ t, |(finMixture μ row).pmf t - (finMixture ν row).pmf t|) ≤
      C * ∑ i, |μ.pmf i - ν.pmf i|} (1 / 2) := by
  have h := isLeast_finMixture_lipschitz_rowDiameter row
  have hhalf : dobrushin row = 1 / 2 := by
    apply le_antisymm
    · apply h.2
      refine ⟨by norm_num, (sum_abs_finMixture_sub_le_iff_row_pair_bound row
        (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr ?_⟩
      intro i j
      fin_cases i <;> fin_cases j <;>
        (simp only [Fin.sum_univ_two, row_pmf_zero, row_pmf_one]; norm_num)
    · have hp := (sum_abs_finMixture_sub_le_iff_row_pair_bound row h.1.1).mp h.1.2 0 1
      simp only [Fin.sum_univ_two, row_pmf_zero, row_pmf_one] at hp
      norm_num at hp
      linarith
  rwa [hhalf] at h

/-- Every initial employment-share gap halves in one period. -/
example (μ ν : FinDist (Fin 2)) :
    (finMixture μ row).pmf 0 - (finMixture ν row).pmf 0 = (μ.pmf 0 - ν.pmf 0) / 2 := by
  simp only [finMixture_pmf, Fin.sum_univ_two, row_pmf_zero, ite_true,
    ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
  linarith [μ.sum_pmf_two, ν.sum_pmf_two]

example (P : Unit → FinDist Bool) : dobrushin P = 0 :=
  dobrushin_eq_zero_of_subsingleton P

example {S T : Type*} [Fintype S] [Fintype T] [Nonempty S] [DecidableEq S]
    (P : S → FinDist T) :
    ∃ i j : S, (∑ t, |(P i).pmf t - (P j).pmf t|) = 2 * dobrushin P ∧
      (∑ t, |(finMixture (pure i) P).pmf t - (finMixture (pure j) P).pmf t|) =
        dobrushin P * ∑ s, |(pure i).pmf s - (pure j).pmf s| :=
  exists_pure_finMixture_eq_dobrushin P

end MathEconLib.Probability.FinDist
