/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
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
