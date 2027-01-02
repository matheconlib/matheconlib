/-
Copyright (c) 2026 Victor H. Aguiar, Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar, Yuanhongde Wang
-/
module

import MathEconLib.RevealedPreference
import MathEconLibExamples.RevealedPreference

/-!
# Checked finite Afriat applications

Import the canonical worked examples rather than duplicating their data or proofs.
The positive application supplies a regular rationalizer; the negative application
excludes both regular rationalization and a positive-multiplier Afriat certificate.
-/

-- This module only contains anonymous compile-time clients.
set_option linter.privateModule false

open MathEconLib.RevealedPreference MathEconLibExamples.RevealedPreference

example : GARP twoDataset := two_garp

example (x : Bundle 2) :
    twoUtility x = min (x 0 + 2 * x 1) (2 * x 0 + x 1) :=
  twoUtility_eq_min x

example (t : Fin 2) : twoUtility (twoDataset.choice t) = twoLevels t :=
  twoUtility_eq_observed t

example : UtilityRationalizes twoDataset twoUtility := twoUtility_rationalizes

example : Continuous twoUtility ∧ ConcaveOn ℝ Set.univ twoUtility ∧
    StrictlyIncreasing twoUtility := twoUtility_regular

example : ∃ u : Utility 2, Continuous u ∧ ConcaveOn ℝ Set.univ u ∧
    StrictlyIncreasing u ∧ UtilityRationalizes twoDataset u :=
  two_has_regular_utility

example : ¬ GARP cycleDataset := cycle_not_garp

example (s t : Fin 3) :
    DirectlyRevealedPreferred threeDataset.price threeDataset.choice s t →
      ¬ StrictlyCheaperAt threeDataset.price threeDataset.choice t s :=
  three_no_pairwise_reversal s t

example : ¬ GARP threeDataset := three_not_garp

example : ¬ HasRegularUtilityRationalization threeDataset := three_no_regular_utility

example : ¬ HasRegularUtilityRationalization cycleDataset := cycle_no_regular_utility

example : ∃ u : Utility 2, Continuous u ∧ ConcaveOn ℝ Set.univ u ∧
    StrictlyIncreasing u ∧
    ∀ t, twoDataset.choice t ∈ utilityChoice u (budgetSet twoDataset t) :=
  two_has_regular_utilityChoice

example : ¬ ∃ U lam, PositiveMultipliers lam ∧
    AfriatInequalities U lam cycleDataset.price cycleDataset.choice :=
  cycle_no_afriat_certificate

-- One good and a zero purchase satisfy the minimal dataset assumptions.
private def zeroPurchaseDataset : Dataset 1 (Fin 1) where
  price := fun _ _ => 1
  choice := fun _ _ => 0
  price_pos := by intros; norm_num
  choice_nonneg := by intros; norm_num

-- The named theorem also applies at this boundary: only the zero bundle is affordable.
example : HasRegularUtilityRationalization zeroPurchaseDataset := by
  apply (garp_iff_hasRegularUtilityRationalization zeroPurchaseDataset).mp
  intro s t _ hcheap
  simp [StrictlyCheaperAt, zeroPurchaseDataset, dot, dotProduct] at hcheap

-- Although twoUtility ties the purchases, either can be ranked strictly higher
-- without changing the two observed budget choices.
example (s t : Fin 2) (hne : s ≠ t) :
    ∃ u : Utility 2, Continuous u ∧ ConcaveOn ℝ Set.univ u ∧ StrictlyIncreasing u ∧
      (∀ i, twoDataset.choice i ∈ utilityChoice u (budgetSet twoDataset i)) ∧
      u (twoDataset.choice s) < u (twoDataset.choice t) := by
  let r (i : Fin 2) : ℕ := if i = s then 0 else 1
  have only_self (i j : Fin 2)
      (h : DirectlyRevealedPreferred twoDataset.price twoDataset.choice i j) : i = j := by
    fin_cases i <;> fin_cases j <;>
      norm_num [DirectlyRevealedPreferred, twoDataset, twoPrices, twoChoices,
        dot, dotProduct, Fin.sum_univ_succ] at h <;> rfl
  have strict (i j : Fin 2) (h : StrictlyCheaperAt twoDataset.price twoDataset.choice i j) :
      r j < r i := by
    obtain rfl := only_self i j (le_of_lt h)
    exact (lt_irrefl _ h).elim
  obtain ⟨u, hc, hconc, hi, hu, hr⟩ :=
    (exists_regular_utilityRationalization_with_ranking_iff twoDataset r).mpr
      ⟨fun i j h => le_of_eq (congrArg r (only_self i j h).symm), strict⟩
  refine ⟨u, hc, hconc, hi, (utilityRationalizes_iff_mem_utilityChoice _ _).mp hu, ?_⟩
  rw [lt_iff_not_ge, hr]
  simp [r, hne.symm]

-- The first two purchases in the three-cycle are incomparable coordinatewise.
-- In isolation they have a regular rationalizer, but cannot tie: the second
-- costs 13 on the first budget of 22. Constant ranks pass only the weak test.
example :
    let D := pairDataset threeDataset 0 1
    HasRegularUtilityRationalization D ∧
      ¬ ∃ u : Utility 3, Continuous u ∧ ConcaveOn ℝ Set.univ u ∧ StrictlyIncreasing u ∧
        UtilityRationalizes D u ∧ u (D.choice false) = u (D.choice true) := by
  intro D
  constructor
  · apply hasRegularUtilityRationalization_of_garp
    intro s t hst
    rw [revealedPreferred_bool_iff_directlyRevealedPreferred] at hst
    cases s <;> cases t
    · exact three_no_pairwise_reversal 0 0 hst
    · exact three_no_pairwise_reversal 0 1 hst
    · exact three_no_pairwise_reversal 1 0 hst
    · exact three_no_pairwise_reversal 1 1 hst
  · rintro ⟨u, hc, hconc, hi, hu, htie⟩
    have hr (s t : Bool) : u (D.choice s) ≤ u (D.choice t) ↔ (0 : ℕ) ≤ 0 := by
      cases s <;> cases t <;> simp [htie]
    have hs := ((exists_regular_utilityRationalization_with_ranking_iff D
      (fun _ => (0 : ℕ))).mp ⟨u, hc, hconc, hi, hu, hr⟩).2 false true
    exact (lt_irrefl 0) (hs three_strict_cycle.1)
