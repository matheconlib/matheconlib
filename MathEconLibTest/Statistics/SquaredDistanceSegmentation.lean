/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Statistics.SquaredDistanceSegmentation
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! # Finite price segmentation: exact zero loss and sharp one-label failure -/

@[expose] public section

namespace MathEconLibTest.Statistics.SquaredDistanceSegmentation

open MathEconLib.Statistics
open scoped BigOperators

/-- Two hypothetical observed scalar prices, in common monetary units. -/
def prices (i : Fin 2) : ℝ := if i = 0 then 0 else 2

/-- With only one segment, the exact squared-error lower bound is two. -/
theorem one_label_lower (c : Fin 1 → ℝ) (g : Fin 2 → Fin 1) :
    (2 : ℝ) ≤ ∑ t, dist (prices t) (c (g t)) ^ 2 := by
  have h := same_label_squared_loss_lower prices c g (i := 0) (j := 1)
    (by decide) (Subsingleton.elim _ _)
  have he : dist (prices 0) (prices 1) ^ 2 / 2 = (2 : ℝ) := by
    norm_num [prices, Real.dist_eq]
  rw [he] at h
  exact h

/-- The midpoint representative attains that lower bound. -/
theorem one_label_attained :
    (∑ t : Fin 2, dist (prices t) (1 : ℝ) ^ 2) = 2 := by
  norm_num [prices, Fin.sum_univ_two, Real.dist_eq]

/-- Distinct observations cannot be matched exactly with a single label. -/
theorem one_label_no_zero :
    ¬ ∃ (c : Fin 1 → ℝ) (g : Fin 2 → Fin 1),
      (∑ t, dist (prices t) (c (g t)) ^ 2) = 0 := by
  rintro ⟨c, g, hg⟩
  have h := one_label_lower c g
  rw [hg] at h
  norm_num at h

/-- With two labels the exact zero optimum is attained, applying the cardinality theorem. -/
theorem two_labels_zero :
    ∃ (c : Fin 2 → ℝ) (g : Fin 2 → Fin 2),
      (∑ t, dist (prices t) (c (g t)) ^ 2) = 0 := by
  classical
  apply (exists_segmentation_zero_iff prices 2).2
  calc
    _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_image_le
    _ = 2 := by simp

/-- A repeated observation counts in the loss but does not require another label. -/
def repeatedPrices (i : Fin 3) : ℝ := if i = 2 then 2 else 0

/-- Two labels still suffice for three rows with only two distinct values. -/
theorem repeated_values_zero :
    ∃ (c : Fin 2 → ℝ) (g : Fin 3 → Fin 2),
      (∑ t, dist (repeatedPrices t) (c (g t)) ^ 2) = 0 := by
  classical
  apply (exists_segmentation_zero_iff repeatedPrices 2).2
  have hsub : Finset.univ.image repeatedPrices ⊆ ({0,2} : Finset ℝ) := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    fin_cases i <;> norm_num [repeatedPrices]
  calc
    _ ≤ ({0,2} : Finset ℝ).card := Finset.card_le_card hsub
    _ = 2 := by norm_num

/-- An empty sample requires no labels. -/
theorem empty_zero_labels :
    ∃ (c : Fin 0 → ℝ) (g : Fin 0 → Fin 0),
      (∑ t, dist (Fin.elim0 (α := ℝ) t) (c (g t)) ^ 2) = 0 := by
  refine ⟨Fin.elim0, Fin.elim0, ?_⟩
  simp

/-- With any observed row, assigning zero labels is impossible independently of loss. -/
theorem nonempty_zero_labels_impossible :
    ¬ ∃ _g : Fin 2 → Fin 0, True := by
  rintro ⟨g, _⟩
  exact Fin.elim0 (g 0)

end MathEconLibTest.Statistics.SquaredDistanceSegmentation
