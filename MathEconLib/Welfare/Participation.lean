/-
Copyright (c) 2026 Tetsuya Kaji, Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji, Yuanhongde Wang
-/
module

public import MathEconLib.Welfare.Transport
public import Mathlib.Data.Set.Card

/-!
# Pareto efficiency under attendance constraints

The feasible set stays fixed. For an absence budget, count agents who do not weakly
prefer a proposed improvement. For a minimum attendance quota, count those who do.
A positive exact quota reduces to the corresponding minimum quota by keeping a strict
beneficiary when shrinking an electorate. The agent type need not be finite.

The cardinality criteria and proofs were contributed by
[Tetsuya Kaji](https://github.com/matheconlib/matheconlib/pull/1957#pullrequestreview-6542793084).
-/

@[expose] public section

namespace MathEconLib.Welfare

open Preferences

variable {I X : Type*} (R : I → Preference X) {F : Set X} {x : X}

/-- Pareto efficiency survives the absence of at most `k` agents exactly when the candidate is
feasible and, for each feasible alternative with a strict beneficiary, more than `k` agents fail
the weak comparison. For incomplete preferences, incomparability also counts. -/
theorem forall_isParetoEfficient_domRestrict_encard_compl_le_iff (k : ℕ∞) :
    (∀ A : Set I, Aᶜ.encard ≤ k → IsParetoEfficient (A.domRestrict R) F x) ↔
      x ∈ F ∧ ∀ y ∈ F, (∃ i, (R i).lt x y) → k < {i | ¬ (R i).le x y}.encard := by
  have h : IsUpperSet {A : Set I | Aᶜ.encard ≤ k} :=
    fun _ _ hAB hA ↦ (Set.encard_le_encard (Set.compl_subset_compl.mpr hAB)).trans hA
  refine (forall_isParetoEfficient_domRestrict_iff_of_isUpperSet R h
    ⟨Set.univ, by simp⟩).trans ?_
  simp only [Set.mem_ofPred_eq, Set.compl_ofPred, not_le]

/-- Pareto efficiency survives the absence of at most one agent exactly when the candidate
is feasible and each feasible alternative with a strict beneficiary fails the weak comparison
for at least two distinct agents. For incomplete preferences, incomparability also counts. -/
theorem forall_isParetoEfficient_domRestrict_compl_subsingleton_iff :
    (∀ A : Set I, Aᶜ.Subsingleton → IsParetoEfficient (A.domRestrict R) F x) ↔
      x ∈ F ∧ ∀ y ∈ F, (∃ i, (R i).lt x y) → {i | ¬ (R i).le x y}.Nontrivial := by
  simpa only [Set.encard_le_one_iff_subsingleton, Set.one_lt_encard_iff_nontrivial] using
    forall_isParetoEfficient_domRestrict_encard_compl_le_iff R (F := F) (x := x) 1

/-- For a positive quota `m`, efficiency for every electorate of exactly `m` agents is equivalent
to efficiency for every electorate of at least `m` agents. -/
theorem forall_isParetoEfficient_domRestrict_encard_eq_iff {m : ℕ∞} (hm : 1 ≤ m) :
    (∀ A : Set I, A.encard = m → IsParetoEfficient (A.domRestrict R) F x) ↔
      ∀ A : Set I, m ≤ A.encard → IsParetoEfficient (A.domRestrict R) F x := by
  refine ⟨fun h A hA ↦ ?_, fun h A hA ↦ h A hA.ge⟩
  have shrink (i : I) (hi : i ∈ A) : ∃ C : Set I, i ∈ C ∧ C ⊆ A ∧ C.encard = m := by
    simpa using Set.exists_superset_subset_encard_eq (Set.singleton_subset_iff.mpr hi)
      (by simpa using hm) hA
  obtain ⟨a, ha⟩ := Set.one_le_encard_iff_nonempty.mp (hm.trans hA)
  obtain ⟨B, _, _, hB⟩ := shrink a ha
  refine (isParetoEfficient_iff _ _ _).mpr ⟨(h B hB).1, fun y hy hxy ↦ ?_⟩
  obtain ⟨hle, i, hiA, hi⟩ := (paretoImprovement_domRestrict_iff R A x y).mp hxy
  obtain ⟨C, hiC, hCA, hC⟩ := shrink i hiA
  exact ((isParetoEfficient_iff _ _ _).mp (h C hC)).2 y hy <|
    (paretoImprovement_domRestrict_iff R C x y).mpr ⟨fun j hj ↦ hle j (hCA hj), i, hiC, hi⟩

/-- Efficiency for every electorate of at least `m` agents, for an attainable quota `m`. -/
theorem forall_isParetoEfficient_domRestrict_le_encard_iff {m : ℕ∞}
    (hm : m ≤ (Set.univ : Set I).encard) :
    (∀ A : Set I, m ≤ A.encard → IsParetoEfficient (A.domRestrict R) F x) ↔
      x ∈ F ∧ ∀ y ∈ F, (∃ i, (R i).lt x y) → {i | (R i).le x y}.encard < m := by
  have h : IsUpperSet {A : Set I | m ≤ A.encard} :=
    fun _ _ hAB hA ↦ le_trans hA (Set.encard_le_encard hAB)
  refine (forall_isParetoEfficient_domRestrict_iff_of_isUpperSet R h ⟨_, hm⟩).trans ?_
  simp only [Set.mem_ofPred_eq, not_le]

end MathEconLib.Welfare
