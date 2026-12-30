/-
Copyright (c) 2026 Bo Cowgill, Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill, Yuanhongde Wang
-/
module

public import MathEconLib.Choice.Maximizers
public import MathEconLib.Welfare.Pareto
public import Mathlib.Order.Preorder.Chain
import Mathlib.Data.Nat.Find

/-!
# Unanimous choice and Pareto efficiency

A unanimous choice maximizer is at least as good as every feasible alternative for every agent.
When agents disagree, an efficient alternative can be incomparable with another feasible one.
-/

@[expose] public section

namespace MathEconLib.Welfare

open Preferences

/-- A greatest feasible outcome for the unanimous preference is Pareto efficient. -/
theorem isParetoEfficient_of_mem_maximizers {I X : Type*} {R : I → Preference X}
    {F : Set X} {x : X} (hx : x ∈ Choice.maximizers (unanimousPreference R) F) :
    IsParetoEfficient R F x := by
  let := (unanimousPreference R).toPreorder
  exact IsGreatest.maximal (show IsGreatest F x from hx)

/-- On a finite menu, a natural-valued score can select exactly `T` if and only if `T` is
nonempty whenever the menu is, consists of Pareto efficient outcomes, and retains every
feasible outcome unanimously indifferent to a selected one. For an efficient outcome,
any feasible unanimous weak upgrade is such a tie.

The score respects unanimous weak comparisons everywhere and strictly rewards every
Pareto improvement into the menu. It may rank incomparable outcomes differently and
need not represent the unanimous preference. Neither outcomes nor agents need be finite. -/
theorem exists_pareto_score_maximizers_iff {I X : Type*} (R : I → Preference X)
    {F : Set X} (hF : F.Finite) (T : Set X) :
    (∃ s : X → ℕ, (∀ x y, (unanimousPreference R).le x y → s x ≤ s y) ∧
      (∀ x, ∀ y ∈ F, ParetoImprovement R x y → s x < s y) ∧
      Choice.maximizers (Preference.ofUtility s) F = T) ↔
    (F.Nonempty → T.Nonempty) ∧
      ∀ x ∈ T, IsParetoEfficient R F x ∧
        ∀ y ∈ F, (unanimousPreference R).le x y → y ∈ T := by
  classical
  constructor
  · rintro ⟨s, hmono, hstrict, rfl⟩
    refine ⟨Choice.maximizers_nonempty_of_finite (CompletePreference.ofUtility s) hF, ?_⟩
    intro x hx
    obtain ⟨hxF, hmax⟩ := (Choice.mem_maximizers_ofUtility s).mp hx
    constructor
    · exact (isParetoEfficient_iff R F x).mpr
        ⟨hxF, fun y hy hxy ↦ (hstrict x y hy hxy).not_ge (hmax hy)⟩
    · intro y hy hxy
      exact (Choice.mem_maximizers_ofUtility s).mpr
        ⟨hy, fun _ hz ↦ (hmax hz).trans (hmono x y hxy)⟩
  · rintro ⟨hne, hT⟩
    let P := unanimousPreference R
    -- Give the entire menu as lower contour to every outcome above a selected one.
    let D (x : X) := hF.toFinset.filter fun z ↦ P.le z x ∨ ∃ t ∈ T, P.le t x
    have mem_D (z x : X) : z ∈ D x ↔ z ∈ F ∧ (P.le z x ∨ ∃ t ∈ T, P.le t x) := by
      simp only [D, Finset.mem_filter, Set.Finite.mem_toFinset]
    have mono {x y : X} (hxy : P.le x y) : D x ⊆ D y := by
      intro z hz
      obtain ⟨hzF, h⟩ := (mem_D z x).mp hz
      refine (mem_D z y).mpr ⟨hzF, ?_⟩
      rcases h with hzx | ⟨t, ht, htx⟩
      · exact Or.inl (P.le_trans hzx hxy)
      · exact Or.inr ⟨t, ht, P.le_trans htx hxy⟩
    have top {t : X} (ht : t ∈ T) (x : X) : D x ⊆ D t := by
      intro z hz
      exact (mem_D z t).mpr ⟨((mem_D z x).mp hz).1, Or.inr ⟨t, ht, P.le_rfl⟩⟩
    refine ⟨fun x ↦ (D x).card, fun _ _ h ↦ Finset.card_le_card (mono h), ?_, ?_⟩
    · intro x y hy hxy
      have hlt := (unanimousPreference_lt_iff R x y).mpr hxy
      refine Finset.card_lt_card ⟨mono hlt.1, fun hsub ↦ ?_⟩
      have hyx := hsub ((mem_D y y).mpr ⟨hy, Or.inl P.le_rfl⟩)
      rcases ((mem_D y x).mp hyx).2 with h | ⟨t, ht, htx⟩
      · exact hlt.2 h
      · have hty := P.lt_of_le_of_lt htx hlt
        exact hty.2 ((hT t ht).1.2 hy hty.1)
    · ext x
      rw [Choice.mem_maximizers_ofUtility]
      constructor
      · rintro ⟨hx, hmax⟩
        obtain ⟨t, ht⟩ := hne ⟨x, hx⟩
        have heq := Finset.eq_of_subset_of_card_le (top ht x) (hmax (hT t ht).1.1)
        have htx : t ∈ D x := heq.symm ▸ (mem_D t t).mpr ⟨(hT t ht).1.1, Or.inl P.le_rfl⟩
        rcases ((mem_D t x).mp htx).2 with h | ⟨u, hu, h⟩
        · exact (hT t ht).2 x hx h
        · exact (hT u hu).2 x hx h
      · exact fun hx ↦ ⟨(hT x hx).1.1, fun y _ ↦ Finset.card_le_card (top hx y)⟩

/-- On the whole outcome space, a permissible nonempty selection can be implemented
with scores in `0, …, k` exactly when each strict Pareto chain outside the selection
has at most `k` vertices. Thus on a finite space the least possible maximum score is
the longest such chain's cardinality, zero if everything is selected.

The whole-space hypothesis matters: an infeasible predecessor can also need a level
below a selected outcome. The bound itself does not require a finite outcome space. -/
theorem exists_bounded_pareto_score_maximizers_iff {I X : Type*} (R : I → Preference X)
    {T : Set X} (hne : T.Nonempty)
    (hT : ∀ x ∈ T, IsParetoEfficient R Set.univ x ∧
      ∀ y, (unanimousPreference R).le x y → y ∈ T) (k : ℕ) :
    (∃ s : X → ℕ, (∀ x, s x ≤ k) ∧
      (∀ x y, (unanimousPreference R).le x y → s x ≤ s y) ∧
      (∀ x y, ParetoImprovement R x y → s x < s y) ∧
      Choice.maximizers (Preference.ofUtility s) Set.univ = T) ↔
    ∀ C : Finset X, (∀ x ∈ C, x ∉ T) → IsChain (ParetoImprovement R) (C : Set X) →
      C.card ≤ k := by
  classical
  obtain ⟨t, ht⟩ := hne
  constructor
  · rintro ⟨s, hbound, _, hstrict, heq⟩ C hout hc
    -- The scores along the chain inject into the levels strictly below the top.
    refine (Finset.card_le_card_of_injOn (t := Finset.range k) s ?_ ?_).trans
      (Finset.card_range k).le
    · intro x hx
      apply Finset.mem_range.mpr
      by_contra! h
      apply hout x hx
      rw [← heq, Choice.mem_maximizers_ofUtility]
      exact ⟨Set.mem_univ _, fun y _ ↦ (hbound y).trans h⟩
    · intro x hx y hy he
      by_contra hne
      rcases hc hx hy hne with h | h
      · exact (hstrict x y h).ne he
      · exact (hstrict y x h).ne he.symm
  · intro hcap
    let P := unanimousPreference R
    -- Count vertices strictly below x; at a selected point admit all outside chains.
    let level (x : X) (n : ℕ) := ∃ C : Finset X, C.card = n ∧
      IsChain (ParetoImprovement R) (C : Set X) ∧
      ∀ z ∈ C, z ∉ T ∧ (P.lt z x ∨ x ∈ T)
    let s (x : X) := Nat.findGreatest (level x) k
    have attain (x : X) : level x (s x) := by
      apply Nat.findGreatest_spec (Nat.zero_le k)
      exact ⟨∅, rfl, by simp, by simp⟩
    have mono {x y : X} (h : P.le x y ∨ y ∈ T) : s x ≤ s y := by
      obtain ⟨C, he, hc, hm⟩ := attain x
      refine Nat.le_findGreatest (Nat.findGreatest_le _) ⟨C, he, hc, ?_⟩
      intro z hz
      refine ⟨(hm z hz).1, ?_⟩
      rcases h with hxy | hy
      · exact (hm z hz).2.imp (fun hzx ↦ P.lt_of_lt_of_le hzx hxy)
          (fun hx ↦ (hT x hx).2 y hxy)
      · exact Or.inr hy
    have step {x y : X} (hx : x ∉ T) (h : P.lt x y ∨ y ∈ T) : s x < s y := by
      obtain ⟨C, he, hc, hm⟩ := attain x
      have below (z) (hz : z ∈ C) : P.lt z x := (hm z hz).2.resolve_right hx
      have fresh : x ∉ C := fun hxC ↦ P.lt_irrefl x (below x hxC)
      have chain : IsChain (ParetoImprovement R) (↑(insert x C) : Set X) := by
        rw [Finset.coe_insert]
        exact hc.insert fun z hz _ ↦ Or.inr ((unanimousPreference_lt_iff R z x).mp (below z hz))
      have out : ∀ z ∈ insert x C, z ∉ T := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hx
        · exact (hm z hz).1
      have size : (insert x C).card = s x + 1 := by
        rw [Finset.card_insert_of_notMem fresh, he]
      refine Nat.le_findGreatest (size.ge.trans (hcap _ out chain)) ⟨insert x C, size, chain, ?_⟩
      intro z hz
      refine ⟨out z hz, ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact h
      · exact h.imp_left (P.lt_trans (below z hz))
    refine ⟨s, fun _ ↦ Nat.findGreatest_le _, fun _ _ h ↦ mono (.inl h), ?_, ?_⟩
    · intro x y h
      refine step (fun hx ↦ ?_) (.inl ((unanimousPreference_lt_iff R x y).mpr h))
      exact ((isParetoEfficient_iff R Set.univ x).mp (hT x hx).1).2 y (Set.mem_univ _) h
    · ext x
      rw [Choice.mem_maximizers_ofUtility]
      exact ⟨fun h ↦ by_contra fun hx ↦ (step hx (.inr ht)).not_ge (h.2 (Set.mem_univ t)),
        fun hx ↦ ⟨Set.mem_univ _, fun _ _ ↦ mono (.inr hx)⟩⟩

end MathEconLib.Welfare
