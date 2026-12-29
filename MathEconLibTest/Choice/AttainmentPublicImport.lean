/-
Copyright (c) 2026 Bo Cowgill, Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill, Yuanhongde Wang
-/
import MathEconLib.Choice

/-!
# Public attainment and nonparticipation interface

Import only the choice umbrella. The predicates unfold to the original greatest-element and
comparison conditions, and the strict and correspondence characterizations require no finite
carrier, decidability, or implicit order on alternatives or bundles.
-/

open MathEconLib.Choice MathEconLib.Choice.ChoiceFunction MathEconLib.Preferences

example {α β : Type*} (pref : LinearOrder β) (bundle : β ↪ Set α) (Y : Set α) :
    HasBundleOptimum pref bundle Y ↔ (letI := pref; ∃ b, IsGreatest {c | bundle c ⊆ Y} b) :=
  Iff.rfl

example {α : Type*} (pref : LinearOrder (Option α)) (Y : Set α) :
    OutsideOptionOptimal pref Y ↔ ∀ x ∈ Y, pref.le (some x) none := Iff.rfl

example {α : Type*} (pref : LinearOrder (Option α)) (Y : Set α) :
    ofOptionLinearOrder pref Y = ∅ ↔
      ¬ HasBundleOptimum pref optionBundle Y ∨ OutsideOptionOptimal pref Y :=
  ofOptionLinearOrder_eq_empty_iff pref Y

example {α : Type*} (pref : LinearOrder (Option α)) {Y : Set α}
    (h : HasBundleOptimum pref optionBundle Y) :
    ofOptionLinearOrder pref Y = ∅ ↔ OutsideOptionOptimal pref Y :=
  ofOptionLinearOrder_eq_empty_iff_of_hasBundleOptimum pref h

example {α β : Type*} (pref : LinearOrder β) (bundle : β ↪ Set α) (Y : Set α) :
    HasBundleOptimum pref bundle Y ↔
      (optimalBundles (Preference.ofPreorder pref.toPreorder) bundle Y).Nonempty :=
  hasBundleOptimum_iff_optimalBundles_nonempty pref bundle Y

example {α : Type*} (pref : LinearOrder (Option α)) (Y : Set α) :
    OutsideOptionOptimal pref Y ↔
      ∅ ∈ optimalBundles (Preference.ofPreorder pref.toPreorder) optionBundle Y :=
  outsideOptionOptimal_iff_empty_mem_optimalBundles pref Y

example {α : Type*} (pref : LinearOrder (Option α)) :
    (ofOptionLinearOrder pref).Consistent ↔ ∀ Y, HasBundleOptimum pref optionBundle Y :=
  consistent_ofOptionLinearOrder_iff_hasBundleOptimum pref

example {α β : Type*} (pref : LinearOrder β) (bundle : β ↪ Set α)
    (fin : ∀ b, (bundle b).Finite) :
    (ofBundleOrder pref bundle).Consistent ↔
      ∀ Y, (∃ b, bundle b ⊆ Y) → HasBundleOptimum pref bundle Y :=
  consistent_ofBundleOrder_iff_of_finite_bundles pref bundle fin

example {α β : Type*} (pref : LinearOrder β) (bundle : β ↪ Set α) :
    (ofBundleOrder pref bundle).Consistent ↔
      ∀ Y Z, Z ⊆ Y → (ofBundleOrder pref bundle Z).Nonempty →
        HasBundleOptimum pref bundle Y :=
  consistent_ofBundleOrder_iff pref bundle

example {α β : Type*} (pref : LinearOrder β) (bundle : β ↪ Set α)
    (localOpt : ∀ b, HasBundleOptimum pref bundle (bundle b)) :
    (ofBundleOrder pref bundle).Consistent ↔
      ∀ Y, (∃ b, bundle b ⊆ Y) → HasBundleOptimum pref bundle Y :=
  consistent_ofBundleOrder_iff_of_local_attainment pref bundle localOpt

example {α A : Type*} [Finite A] (counterparty : α → A)
    (pref : LinearOrder (FeasibleBundle counterparty)) :
    (ofFeasibleBundleOrder counterparty pref).Consistent ↔
      ∀ Y, HasBundleOptimum pref (feasibleBundleEmbedding counterparty) Y :=
  consistent_ofFeasibleBundleOrder_iff counterparty pref

-- Larger indices are better. The full menu has no best pair, but the first pair
-- is chosen when offered alone. Thus the empty fallback violates IRC.
private def adjacentPairs : ℕ ↪ Set ℕ where
  toFun n := {2 * n, 2 * n + 1}
  inj' := by
    intro i j h
    change ({2 * i, 2 * i + 1} : Set ℕ) = {2 * j, 2 * j + 1} at h
    have hi : 2 * i ∈ ({2 * j, 2 * j + 1} : Set ℕ) := by
      rw [← h]
      exact Set.mem_insert _ _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    omega

example : ofBundleOrder inferInstance adjacentPairs Set.univ = ∅ ∧
    ofBundleOrder inferInstance adjacentPairs {0, 1} = {0, 1} ∧
    ¬ (ofBundleOrder inferInstance adjacentPairs).Consistent := by
  have noBest : ¬ HasBundleOptimum inferInstance adjacentPairs Set.univ := by
    rintro ⟨n, _, best⟩
    exact Nat.not_succ_le_self n (best (Set.subset_univ (adjacentPairs (n + 1))))
  have first : ofBundleOrder inferInstance adjacentPairs {0, 1} = {0, 1} := by
    apply ofBundleOrder_eq_of_max _ adjacentPairs (b := 0) (Set.Subset.refl _)
    intro n hn
    have hn' : 2 * n ∈ ({0, 1} : Set ℕ) := hn (Set.mem_insert _ _)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn'
    change n ≤ 0
    omega
  refine ⟨ofBundleOrder_eq_empty_of_not_hasBundleOptimum _ _ noBest, first, fun hc ↦ ?_⟩
  apply noBest
  apply (consistent_ofBundleOrder_iff _ _).mp hc _ {0, 1} (Set.subset_univ _)
  rw [first]
  exact ⟨0, Set.mem_insert _ _⟩

-- Without local attainment, IRC can hold purely because every choice falls back to ∅.
private def tails : ℕ ↪ Set ℕ where
  toFun n := Set.Ici n
  inj' := by
    intro i j h
    change Set.Ici i = Set.Ici j at h
    have hj : j ∈ Set.Ici i := by rw [h]; exact Nat.le_refl j
    have hi : i ∈ Set.Ici j := by rw [← h]; exact Nat.le_refl i
    exact le_antisymm hj hi

private theorem tails_not_attained (Y : Set ℕ) :
    ¬ HasBundleOptimum inferInstance tails Y := by
  rintro ⟨n, hn, best⟩
  have sub : tails (n + 1) ⊆ Y :=
    fun _ hx ↦ hn (show n ≤ _ from le_trans (Nat.le_succ n) hx)
  exact Nat.not_succ_le_self n (best sub)

example : (ofBundleOrder inferInstance tails).Consistent ∧
    (∃ b, tails b ⊆ Set.univ) ∧ ¬ HasBundleOptimum inferInstance tails Set.univ := by
  refine ⟨?_, ⟨0, Set.subset_univ _⟩, tails_not_attained _⟩
  intro Y Z _ _
  exact (ofBundleOrder_eq_empty_of_not_hasBundleOptimum _ _ (tails_not_attained Z)).trans
    (ofBundleOrder_eq_empty_of_not_hasBundleOptimum _ _ (tails_not_attained Y)).symm
