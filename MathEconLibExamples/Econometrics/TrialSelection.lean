/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.ForMathlib.TrialSelection
public import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Choosing a rank-size set of experimental measurements

Three candidate linear measurements of two latent economic factors have rows
(3,0), (3,1), (0,2). Every two-row choice is independent, as its determinant is
nonzero. The native rank-two matroid on three trial labels is therefore a valid
finite menu in this example. The row squared lengths are 9, 10, and 4. A supplied
descending-score greedy trace chooses rows 1 and 0, rejecting row 2; this is a
maximum additive score among rank-size measurements.

Nevertheless the chosen Gram determinant is only 9, versus 36 for rows 1 and 2.
Even using log row norms rather than row norms picks the same two rows. This is a
genuine deterministic design obstruction: independent rows need not be orthogonal.
It does not claim a statistical identification result or displace the separate
weighted maximum-determinant error certificate.
-/

@[expose] public noncomputable section

open scoped BigOperators
open MathEconLib.ForMathlib.TrialSelection

namespace MathEconLibExamples.Econometrics.TrialSelection

/-- Native rank-two independence matroid for three available measurements. -/
def trialMatroid : Matroid (Fin 3) :=
  (IndepMatroid.ofFinset Set.univ (fun S : Finset (Fin 3) => S.card ≤ 2)
    (by simp)
    (fun _ _ hJ hIJ => (Finset.card_le_card hIJ).trans hJ)
    (by
      intro I J _ hJ hIJ
      obtain ⟨a, haJ, haI⟩ := Finset.exists_mem_notMem_of_card_lt_card hIJ
      refine ⟨a, haJ, haI, ?_⟩
      rw [Finset.card_insert_of_notMem haI]
      omega)
    (by simp)).matroid

@[simp] theorem trialMatroid_ground : trialMatroid.E = Set.univ := rfl

/-- The independence predicate is exactly cardinality at most two. -/
theorem trialMatroid_indep (S : Finset (Fin 3)) :
    trialMatroid.Indep (S : Set (Fin 3)) ↔ S.card ≤ 2 := by
  unfold trialMatroid
  rw [IndepMatroid.matroid_indep_iff, IndepMatroid.ofFinset_indep]

theorem trialMatroid_base_of_card_two (S : Finset (Fin 3)) (hcard : S.card = 2) :
    trialMatroid.IsBase (S : Set (Fin 3)) := by
  apply ((trialMatroid_indep S).mpr hcard.le).isBase_of_forall_insert
  intro a ha
  have hnot : a ∉ S := ha.2
  rw [← Finset.coe_insert, trialMatroid_indep, Finset.card_insert_of_notMem hnot, hcard]
  decide

/-- The selected measurement labels, in descending score order 1 then 0. -/
def chosen : Finset (Fin 3) := {0, 1}

/-- The three descending-weight superlevel sets. -/
def level (k : Fin 3) : Finset (Fin 3) :=
  if k = 0 then {1} else if k = 1 then {0, 1} else Finset.univ

/-- Differences between successive weight levels: 10, 9 and 4. -/
def increment (k : Fin 3) : ℝ := if k = 0 then 1 else if k = 1 then 5 else 4

/-- The exact three squared-norm marginal scores. -/
def score (a : Fin 3) : ℝ := layerWeight Finset.univ level increment 0 a

theorem score_values : score 0 = 9 ∧ score 1 = 10 ∧ score 2 = 4 := by
  norm_num [score, layerWeight, level, increment, Fin.sum_univ_three]

/-- The greedy trace includes a genuine rejection: the omitted third row is dependent
when added to the two chosen rows. Both higher thresholds were already fully chosen. -/
theorem trace_rejections (k : Fin 3) (a : Fin 3) (ha : a ∈ level k)
    (hnot : a ∉ chosen) :
    ∃ S : Finset (Fin 3), S ⊆ chosen ∩ level k ∧
      ¬trialMatroid.Indep ((insert a S : Finset (Fin 3)) : Set (Fin 3)) := by
  have hcase : level k ⊆ chosen ∨ level k = Finset.univ := by
    fin_cases k
    · left
      decide
    · left
      decide
    · right
      decide
  rcases hcase with h | h
  · exact (hnot (h ha)).elim
  · refine ⟨chosen, by simp [h], ?_⟩
    rw [trialMatroid_indep, Finset.card_insert_of_notMem hnot]
    decide

/-- A real rank-size measurement client of the generic greedy certificate. -/
theorem chosen_is_optimal (C : Finset (Fin 3)) (hC : C.card = 2) :
    (∑ a ∈ C, score a) ≤ ∑ a ∈ chosen, score a := by
  apply layerWeight_optimal_of_rejections trialMatroid Finset.univ level increment 0
    chosen C
  · apply trialMatroid_base_of_card_two
    decide
  · exact trialMatroid_base_of_card_two C hC
  · intro k _
    simp
  · intro k _
    fin_cases k <;> norm_num [increment]
  · intro k _ a ha hnot
    exact trace_rejections k a ha hnot

/-- The actual measurement menu: rows are candidate linear observations. -/
def measurementRows : Matrix (Fin 3) (Fin 2) ℝ := !![3, 0; 3, 1; 0, 2]

/-- The declared additive scores are exactly the squared Euclidean row norms. -/
theorem score_eq_row_norm (a : Fin 3) :
    score a = ∑ j : Fin 2, (measurementRows a j) ^ 2 := by
  fin_cases a <;>
    norm_num [score, layerWeight, level, increment, Fin.sum_univ_three, Fin.sum_univ_two,
      measurementRows]

/-- The actual measurement row matrices of the three rank-two choices. -/
def firstPair : Matrix (Fin 2) (Fin 2) ℝ := !![3, 0; 3, 1]
def secondPair : Matrix (Fin 2) (Fin 2) ℝ := !![3, 1; 0, 2]
def thirdPair : Matrix (Fin 2) (Fin 2) ℝ := !![3, 0; 0, 2]

/-- Every two-row measurement is genuinely independent: the determinant is nonzero. -/
theorem all_pairs_full_rank :
    firstPair.det = 3 ∧ secondPair.det = 6 ∧ thirdPair.det = 6 := by
  norm_num [firstPair, secondPair, thirdPair, Matrix.det_fin_two_of]

/-- The Gram determinant records the actual spectral coupling, not the sum of
individual squared norms. The maximizing additive pair is strictly worse. -/
theorem gram_counterexample :
    (firstPair * firstPair.transpose).det = 9 ∧
      (secondPair * secondPair.transpose).det = 36 ∧
      (thirdPair * thirdPair.transpose).det = 36 := by
  obtain ⟨h1, h2, h3⟩ := all_pairs_full_rank
  norm_num [Matrix.det_mul, Matrix.det_transpose, h1, h2, h3]

/-- Taking log squared-norm scores does not fix the false greedy spectral claim. -/
theorem log_score_counterexample :
    Real.log 9 + Real.log 10 > Real.log 10 + Real.log 4 ∧
      (firstPair * firstPair.transpose).det < (secondPair * secondPair.transpose).det := by
  obtain ⟨h1, h2, _⟩ := gram_counterexample
  constructor
  · have h : Real.log 4 < Real.log 9 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  · rw [h1, h2]
    norm_num

/-- The third pair is an actual orthogonal measurement example with no coupling. -/
theorem orthogonal_control :
    (∑ j : Fin 2, thirdPair 0 j * thirdPair 1 j) = 0 ∧
      (thirdPair * thirdPair.transpose).det = 9 * 4 := by
  constructor
  · norm_num [thirdPair, Fin.sum_univ_two]
  · exact gram_counterexample.2.2.trans (by norm_num)

end MathEconLibExamples.Econometrics.TrialSelection
