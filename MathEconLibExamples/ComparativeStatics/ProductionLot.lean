/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.ComparativeStatics
public import MathEconLibExamples.Choice.ProductionLot
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Monotone selection of production lots

Apply Milgrom and Shannon's Monotone Selection Theorem to the integer production-lot model.
For positive sizes, increasing setup expenditure strictly increases the utility gain from
switching to a larger lot. The comparison works on any fixed menu, including one with gaps.
At holding slope 1, the optimal sets on sizes 1 through 10 are `{4, 5}` at setup expenditure 20
and `{5, 6}` at 30. The two sets can share an optimizer.

Paul Milgrom and Chris Shannon (1994), *Monotone Comparative Statics*, Theorem 4′.
[DOI: 10.2307/2951479](https://doi.org/10.2307/2951479).
-/

@[expose] public section

namespace MathEconLibExamples.ComparativeStatics.ProductionLot

open MathEconLib.Choice MathEconLib.ComparativeStatics MathEconLib.Preferences
open MathEconLib.Examples.Choice.ProductionLot (cost mem_maximizers_iff)

/-- Lot sizes with a strictly positive run. -/
abbrev Lot := {q : ℕ // 0 < q}

/-- Utility is the negative setup and holding cost of a positive lot. -/
noncomputable def utility (b : ℝ) (q : Lot) (a : ℝ) : ℝ := -cost a b q

/-- Larger setup expenditure strictly increases the gain from switching to a larger lot. -/
theorem strictSingleCrossing_utility (b : ℝ) :
    StrictSingleCrossing fun a ↦ Preference.ofUtility (fun q ↦ utility b q a) := by
  apply strictSingleCrossing_ofUtility_of_strictIncreasingDifferences
  intro q r a a' hqr ha
  have hq : (0 : ℝ) < (q.val : ℝ) := by exact_mod_cast q.property
  have hr : (q.val : ℝ) < (r.val : ℝ) := by
    exact_mod_cast (show q.val < r.val from hqr)
  have hdiv := one_div_lt_one_div_of_lt hq hr
  have hgain : 0 < (a' - a) * (1 / (q.val : ℝ) - 1 / (r.val : ℝ)) :=
    mul_pos (sub_pos.mpr ha) (sub_pos.mpr hdiv)
  apply sub_pos.mp
  convert hgain using 1
  unfold utility cost
  simp only [div_eq_mul_inv, one_mul]
  ring

private theorem strongSetLE_self (S : Set Lot) : StrongSetLE S S :=
  (show IsChain (· ≤ ·) S from fun _ _ _ _ _ ↦ le_total _ _).isSublattice.strongSetLE_self

/-- Every optimal lot selection is monotone in setup expenditure on a fixed positive menu.
The menu can have gaps and the optimizer can vary through ties. -/
theorem monotone_optimalLot (b : ℝ) (S : Set Lot) (s : ℝ → Lot)
    (hs : ∀ a, s a ∈ maximizers (Preference.ofUtility (fun q ↦ utility b q a)) S) :
    Monotone s :=
  (strictSingleCrossing_utility b).monotone_selection
    (fun _ ↦ quasisupermodular_of_linearOrder _) (fun _ _ _ ↦ strongSetLE_self S) hs

private def boundedMenu : Set Lot := {q | q.val ≤ 10}

private theorem mem_bounded_maximizers_iff {a : ℝ} {q : Lot} :
    q ∈ maximizers (Preference.ofUtility (fun r ↦ utility 1 r a)) boundedMenu ↔
      q.val ∈ maximizers (Preference.ofUtility fun r ↦ -cost a 1 r) (Set.Icc 1 10) := by
  rw [mem_maximizers_ofUtility, mem_maximizers_ofUtility]
  constructor
  · rintro ⟨hq, hbest⟩
    exact ⟨⟨q.property, hq⟩, fun r hr ↦ hbest (a := ⟨r, hr.1⟩) hr.2⟩
  · rintro ⟨hq, hbest⟩
    exact ⟨hq.2, fun {r} hr ↦ hbest ⟨r.property, hr⟩⟩

private theorem argmax_twenty :
    maximizers (Preference.ofUtility (fun r ↦ utility 1 r 20)) boundedMenu =
      {⟨4, by decide⟩, ⟨5, by decide⟩} := by
  ext ⟨q, hq⟩
  rw [mem_bounded_maximizers_iff, mem_maximizers_iff (by decide) (by norm_num)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.mk.injEq]
  by_cases hq' : q ≤ 10
  · interval_cases q <;> norm_num [Set.mem_Icc]
  · have h4 : q ≠ 4 := by omega
    have h5 : q ≠ 5 := by omega
    simp [Set.mem_Icc, hq', h4, h5]

private theorem argmax_thirty :
    maximizers (Preference.ofUtility (fun r ↦ utility 1 r 30)) boundedMenu =
      {⟨5, by decide⟩, ⟨6, by decide⟩} := by
  ext ⟨q, hq⟩
  rw [mem_bounded_maximizers_iff, mem_maximizers_iff (by decide) (by norm_num)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.mk.injEq]
  by_cases hq' : q ≤ 10
  · interval_cases q <;> norm_num [Set.mem_Icc]
  · have h5 : q ≠ 5 := by omega
    have h6 : q ≠ 6 := by omega
    simp [Set.mem_Icc, hq', h5, h6]

example {q r : Lot} (hq : q ∈ ({⟨4, by decide⟩, ⟨5, by decide⟩} : Set Lot))
    (hr : r ∈ ({⟨5, by decide⟩, ⟨6, by decide⟩} : Set Lot)) : q ≤ r := by
  rw [← argmax_twenty] at hq
  rw [← argmax_thirty] at hr
  exact (strictSingleCrossing_utility 1).le_of_mem_maximizers (by norm_num)
    (quasisupermodular_of_linearOrder _) (strongSetLE_self boundedMenu) hq hr

private def gappyMenu : Set Lot := {⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨9, by decide⟩}

-- The gaps remove the size 5 from both tied pairs.
example : (⟨4, by decide⟩ : Lot) ∈
    maximizers (Preference.ofUtility (fun n ↦ utility 1 n 20)) gappyMenu := by
  rw [mem_maximizers_ofUtility]
  refine ⟨?_, ?_⟩
  · simp only [gappyMenu, Set.mem_insert_iff, Set.mem_singleton_iff, or_true, true_or]
  · intro q hq
    change utility 1 q 20 ≤ utility 1 ⟨4, by decide⟩ 20
    simp only [gappyMenu, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num [utility, cost]

example : (⟨6, by decide⟩ : Lot) ∈
    maximizers (Preference.ofUtility (fun n ↦ utility 1 n 30)) gappyMenu := by
  rw [mem_maximizers_ofUtility]
  refine ⟨?_, ?_⟩
  · simp only [gappyMenu, Set.mem_insert_iff, Set.mem_singleton_iff, or_true, true_or]
  · intro q hq
    change utility 1 q 30 ≤ utility 1 ⟨6, by decide⟩ 30
    simp only [gappyMenu, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num [utility, cost]

example {q r : Lot}
    (hq : q ∈ maximizers (Preference.ofUtility (fun n ↦ utility 1 n 20)) gappyMenu)
    (hr : r ∈ maximizers (Preference.ofUtility (fun n ↦ utility 1 n 30)) gappyMenu) : q ≤ r :=
  (strictSingleCrossing_utility 1).le_of_mem_maximizers (by norm_num)
    (quasisupermodular_of_linearOrder _) (strongSetLE_self gappyMenu) hq hr

end MathEconLibExamples.ComparativeStatics.ProductionLot
