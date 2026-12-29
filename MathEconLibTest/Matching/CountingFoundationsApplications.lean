/-
Copyright (c) 2026 Georges Khater, Yuanhongde Wang and MathEconLib contributors.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Georges Khater, MathEconLib contributors, Yuanhongde Wang
-/
import MathEconLibExamples.Matching.CountingFoundations

/-!
# Checked applications of the counting foundations

Regression checks for `MathEconLibExamples.Matching.CountingFoundations`: an
infeasible threshold and an unmatched man in the unbalanced marriage market, the
counterexamples showing the need for each stability-transfer guard, and the empty
population.
-/

open MathEconLib.Matching MarriageMarket
open MathEconLibExamples.Matching
open MathEconLibExamples.Matching.CountingFoundations

/-! Unmatched man and infeasible threshold. -/

example (μ : UnbalancedMarriage.market.StableMatching) : μ.matching 2 = none :=
  matching_third_man μ

example : StableMatching.thresholdGenerator UnbalancedMarriage.market 2 (some 0) = ⊤ :=
  thresholdGenerator_third_man.1

example : ¬ StableMatching.MeetsThreshold UnbalancedMarriage.market 2 (some 0)
    (StableMatching.thresholdGenerator UnbalancedMarriage.market 2 (some 0)) :=
  thresholdGenerator_third_man.2

-- The feasibility guard cannot be omitted from the generator equivalence.
example : StableMatching.thresholdGenerator UnbalancedMarriage.market 2 (some 0) ≤ ⊤ ∧
    ¬ StableMatching.MeetsThreshold UnbalancedMarriage.market 2 (some 0) ⊤ := by
  refine ⟨le_top, ?_⟩
  rw [← thresholdGenerator_third_man.1]
  exact thresholdGenerator_third_man.2

example (μ : UnbalancedMarriage.market.StableMatching) :
    StableMatching.thresholdGenerator UnbalancedMarriage.market 0 (some 0) ≤ μ ↔
      StableMatching.MeetsThreshold UnbalancedMarriage.market 0 (some 0) μ :=
  thresholdGenerator_first_man_le_iff μ

example : (Finset.univ : Finset (Fin 3)).sup
    (fun m => StableMatching.thresholdGenerator UnbalancedMarriage.market m
      (UnbalancedMarriage.menBest.matching m)) = UnbalancedMarriage.menBest :=
  sup_thresholdGenerators_menBest

example : UnbalancedMarriage.market.IsStableMatching UnbalancedMarriage.crossed :=
  crossed_stable_of_truncateMan

example : 2 ≤ Nat.card UnbalancedMarriage.market.StableMatching ∧
    Nat.card UnbalancedMarriage.market.StableMatching ≤ 27 :=
  card_stableMatching_bounds

/-! Joint thresholds in the unbalanced market. -/

open UnbalancedMarriage in
-- The men's diagonal assignments and the women's crossed assignments are each
-- attainable as a group. Some two of these guarantees already conflict.
example : ∃ m w, ¬ ∃ μ : market.StableMatching,
    market.leM m (diagonal m) (μ.matching m) ∧
    market.leW w (crossed.symm w) (μ.matching.symm w) := by
  by_contra h
  have hp : ∀ m w, ∃ μ : market.StableMatching,
      market.leM m (diagonal m) (μ.matching m) ∧
      market.leW w (crossed.symm w) (μ.matching.symm w) :=
    fun m w => Classical.byContradiction fun hn => h ⟨m, w, hn⟩
  obtain ⟨μ, hm, hw⟩ :=
    (StableMatching.exists_meeting_thresholds_iff_pairwise market diagonal crossed.symm).2 hp
  have h₁ : menBest ≤ μ := (StableMatching.le_iff_menWeaklyPrefer market).2 hm
  have h₂ : μ ≤ womenBest := (StableMatching.le_iff_womenWeaklyPrefer market).2 hw
  exact outcomes_ne (le_antisymm womenBest_le_menBest (h₁.trans h₂))

open UnbalancedMarriage in
-- Only man 0 asks for more than being single. Even so, woman 1 must
-- get man 1 in the least solution: man 0 is taken and man 2 is unacceptable.
example :
    let a : Fin 3 → Option (Fin 2) := fun i => if i = 0 then some 0 else none
    (⨆ i, StableMatching.thresholdGenerator market i (a i)).matching.symm 1 = some 1 := by
  intro a
  let μ := ⨆ i, StableMatching.thresholdGenerator market i (a i)
  have hl := StableMatching.isLeast_isGreatest_meeting_thresholds market a diagonal.symm (by
    intro i w
    by_cases hi : i = 0
    · subst i
      exact ⟨menBest, by change manRank 0 (some 0) ≤ manRank 0 (some 0); decide,
        by let := market.prefW w; exact le_rfl⟩
    · refine ⟨womenBest, ?_, ?_⟩
      · rw [show a i = none from ite_eq_right hi]
        exact womenBest.isStable.1.1 i
      · change womanRank w (diagonal.symm w) ≤ womanRank w (crossed.symm w)
        revert w
        decide)
  have h₀ : μ.matching 0 = some 0 :=
    (show ∀ o, manRank 0 (some 0) ≤ manRank 0 o → o = some 0 by decide) _ (hl.1.1.1 0)
  have h₁ : μ.matching.symm 1 ≠ some 0 := by
    intro heq
    have h := μ.matching.eq_some_iff.mp heq
    rw [h₀] at h
    cases h
  exact (show ∀ o, womanRank 1 (diagonal.symm 1) ≤ womanRank 1 o →
    o ≠ some 0 → o = some 1 by decide) _ (hl.1.1.2 1) h₁

open UnbalancedMarriage in
-- Distinct-pair tests alone would vacuously accept this singleton observation.
example : ¬ (∀ p ∈ ({(2, 0)} : Set (Fin 3 × Fin 2)), ∀ q ∈ ({(2, 0)} : Set (Fin 3 × Fin 2)),
    ∃ μ : market.StableMatching, μ.matching p.1 = some p.2 ∧ μ.matching q.1 = some q.2) := by
  intro h
  obtain ⟨μ, hh⟩ :=
    (StableMatching.exists_matching_couples_iff_pairwise market {(2, 0)}).2 h
  have h₂ : μ.matching 2 = some 0 := hh (2, 0) (Set.mem_singleton _)
  rw [matching_third_man μ] at h₂
  cases h₂

/-! Moving a cutoff below an unacceptable partner. -/

example : cutoffInput.market.ltM cutoffMan (some cutoffWoman) none ∧
    movedMarket.IsStableMatching fullMatching ∧
    ¬ cutoffInput.market.IsStableMatching fullMatching :=
  cutoff_counterexample

/-! An acceptable cutoff that leaves the changed man unmatched. -/

example : UnmatchedCutoff.market.leM 0 none (some 0) ∧
    UnmatchedCutoff.allSingle 0 = none ∧
    (UnmatchedCutoff.market.truncateMan 0 0).IsStableMatching UnmatchedCutoff.allSingle ∧
    ¬ UnmatchedCutoff.market.IsStableMatching UnmatchedCutoff.allSingle :=
  UnmatchedCutoff.matchedness_counterexample

example : UnmatchedCutoff.market.IsBlockingPair UnmatchedCutoff.allSingle 0 1 :=
  UnmatchedCutoff.original_blockingPair

/-! Empty populations. -/

example : Nat.card emptyInput.market.StableMatching = 1 := card_stableMatching_empty

example : Nat.card {μ : emptyInput.market.StableMatching // SupIrred μ} = 0 :=
  card_supIrred_empty
