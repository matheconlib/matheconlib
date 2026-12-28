/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib
import Mathlib.Tactic.FinCases

/-!
# Welfare rankings beyond observed demand

At incomes six and nine, at the same unit prices, the first-good corner is
the common unique demand. Both unobserved test bundles are strictly affordable
at both incomes, yet regular rationalizers disagree about their ranking.
-/

set_option linter.privateModule false

open MathEconLib.RevealedPreference

namespace MathEconLibTest.WelfareIdentification

private def data : Dataset 2 (Fin 2) where
  price := fun _ => ![1, 1]
  choice := fun t => if t = 0 then ![6, 0] else ![9, 0]
  price_pos := by
    intro t i
    fin_cases i <;> norm_num
  choice_nonneg := by
    intro t i
    fin_cases t <;> fin_cases i <;> norm_num

private def x : Bundle 2 := ![2, 0]
private def y : Bundle 2 := ![0, 5]

private theorem corner (t : Fin 2) : data.choice t 1 = 0 := by
  fin_cases t <;> norm_num [data]

/-- The test bundles are unobserved, nonnegative and strictly below both observed budgets. -/
theorem feasible_unobserved (t : Fin 2) :
    Affordable data t x ∧ Affordable data t y ∧
      expenditure data t x < expenditure data t (data.choice t) ∧
      expenditure data t y < expenditure data t (data.choice t) ∧
      x ≠ data.choice t ∧ y ≠ data.choice t := by
  have hx : Nonnegative x := by
    intro i
    fin_cases i <;> norm_num [x]
  have hy : Nonnegative y := by
    intro i
    fin_cases i <;> norm_num [y]
  have hxb : expenditure data t x < expenditure data t (data.choice t) := by
    fin_cases t <;> norm_num [expenditure, dot, dotProduct, Fin.sum_univ_two, x, data]
  have hyb : expenditure data t y < expenditure data t (data.choice t) := by
    fin_cases t <;> norm_num [expenditure, dot, dotProduct, Fin.sum_univ_two, y, data]
  exact ⟨⟨hx, hxb.le⟩, ⟨hy, hyb.le⟩, hxb, hyb,
    by intro he; rw [he] at hxb; exact (lt_irrefl _) hxb,
    by intro he; rw [he] at hyb; exact (lt_irrefl _) hyb⟩

/-- Both data rationalizations are regular and they reverse a strictly affordable comparison. -/
theorem two_income_welfare_reversal :
    ∃ u v : Utility 2,
      (Continuous u ∧ ConcaveOn ℝ Set.univ u ∧ StrictlyIncreasing u ∧
        UtilityRationalizes data u) ∧
      (Continuous v ∧ ConcaveOn ℝ Set.univ v ∧ StrictlyIncreasing v ∧
        UtilityRationalizes data v) ∧ u x < u y ∧ v y < v x := by
  exact corner_welfare_ranking_reversal data (fun _ => rfl) corner x y
    (by norm_num [x, y]) (by norm_num [x, y])

/-- Even unique observed demand does not identify this welfare comparison. -/
theorem explicit_unique_rationalizers :
    (∀ t z, Affordable data t z → z ≠ data.choice t →
      dot ![(2 : ℝ), 1] z < dot ![2, 1] (data.choice t) ∧
      dot ![(3 : ℝ), 1] z < dot ![3, 1] (data.choice t)) ∧
      dot ![(2 : ℝ), 1] x < dot ![2, 1] y ∧
      dot ![(3 : ℝ), 1] y < dot ![3, 1] x := by
  refine ⟨?_, ?_, ?_⟩
  · intro t z hz hn
    exact ⟨first_good_corner_strict data (fun _ => rfl) corner (by norm_num) t z hz hn,
      first_good_corner_strict data (fun _ => rfl) corner (by norm_num) t z hz hn⟩
  · norm_num [dot, dotProduct, Fin.sum_univ_two, x, y]
  · norm_num [dot, dotProduct, Fin.sum_univ_two, x, y]

end MathEconLibTest.WelfareIdentification

#print axioms MathEconLib.RevealedPreference.dot_utility_regular
#print axioms MathEconLib.RevealedPreference.first_good_corner_strict
#print axioms MathEconLib.RevealedPreference.first_good_corner_rationalizes
#print axioms MathEconLib.RevealedPreference.corner_weight_threshold
#print axioms MathEconLib.RevealedPreference.corner_welfare_ranking_reversal
#print axioms MathEconLibTest.WelfareIdentification.feasible_unobserved
#print axioms MathEconLibTest.WelfareIdentification.two_income_welfare_reversal
#print axioms MathEconLibTest.WelfareIdentification.explicit_unique_rationalizers
