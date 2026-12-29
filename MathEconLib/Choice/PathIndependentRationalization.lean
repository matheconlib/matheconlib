/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.Choice.Induced
import Mathlib.Order.Extension.Linear

/-!
# Rationalizing path-independent choice on arbitrary menus

Extend the partial order in which B dominates A when B is chosen from their
union. This yields a greatest feasible bundle on every menu, so equality with
the induced choice never relies on its empty fallback.

For context see Alva (2018), *WARP and combinatorial choice*, JET 173, 320–333,
[DOI](https://doi.org/10.1016/j.jet.2017.11.007). We prove a sufficient condition
for an attained representation, not a characterization of all rationalizable rules.
-/

public section

namespace MathEconLib.Choice.ChoiceFunction

variable {α : Type*} {C : ChoiceFunction α}

/-- A path-independent rule is represented by a single linear order on bundles.
The order attains on every menu, even if both the menu and its choice are infinite. -/
theorem PathIndependent.exists_ofSetLinearOrder_attained (h : C.PathIndependent) :
    ∃ L : LinearOrder (Set α), ofSetLinearOrder L = C ∧
      ∀ Y, HasBundleOptimum L (Function.Embedding.refl (Set α)) Y := by
  let r (A B : Set α) := A = B ∨ C (A ∪ B) = B
  have hr : IsPartialOrder (Set α) r := by
    refine { refl := fun _ ↦ Or.inl rfl, trans := ?_, antisymm := ?_ }
    · rintro A B D (rfl | hab) hbd
      · exact hbd
      rcases hbd with rfl | hbd
      · exact Or.inr hab
      have all : C (A ∪ B ∪ D) = D := by rw [h, hab, hbd]
      have sub : C (A ∪ B ∪ D) ⊆ A ∪ D := by rw [all]; exact Set.subset_union_right
      exact Or.inr ((h.consistent sub (Set.union_subset_union Set.subset_union_left
        (Set.Subset.refl D))).trans all)
    · rintro A B (hab | hab) (hba | hba)
      · exact hab
      · exact hab
      · exact hba.symm
      · rw [Set.union_comm] at hba
        exact hba.symm.trans hab
  obtain ⟨t, ht, ext⟩ := @extend_partialOrder _ r hr
  let package (δ : Type _) (t : δ → δ → Prop) (ht : IsLinearOrder δ t) : LinearOrder δ :=
    { le := t
      le_refl := ht.refl
      le_trans := ht.trans
      le_antisymm := ht.antisymm
      le_total := ht.total
      toDecidableLE := Classical.decRel _ }
  let L := package (Set α) t ht
  have best (Y A : Set α) (ha : A ⊆ Y) : L.le A (C Y) := by
    apply ext A (C Y)
    right
    rw [Set.union_comm, ← h Y A, Set.union_eq_self_of_subset_right ha]
  refine ⟨L, ChoiceFunction.ext fun Y ↦ ?_, fun Y ↦ ?_⟩
  · exact ofSetLinearOrder_eq_of_max L (C.choose_subset Y) (best Y)
  · exact ⟨C Y, C.choose_subset Y, fun {A} ha ↦ best Y A ha⟩

end MathEconLib.Choice.ChoiceFunction
