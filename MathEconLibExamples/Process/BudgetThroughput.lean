/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
# Maximum throughput under a capital budget

At a proposed throughput q each stage buys its shortfall. Every subset of stages
gives a linear budget inequality. The smallest positive-price subset bound is
attained. This is a finite certificate, not a claim about enumeration efficiency.
-/

@[expose] public section

namespace MathEconLibExamples.BudgetThroughput

open MathEconLib MathEconLib.Preferences

variable {I : Type*} [Fintype I]

/-- Affordable nonnegative outputs. -/
def menu (c p : I → ℝ) (B : ℝ) : Set ℝ :=
  {q | 0 ≤ q ∧ ∑ i, p i * max 0 (q - c i) ≤ B}

/-- The subset bound is used only for strictly positive total price. -/
noncomputable def bound (c p : I → ℝ) (B : ℝ) (s : Finset I) : ℝ :=
  (B + ∑ i ∈ s, p i * c i) / ∑ i ∈ s, p i

variable {c p : I → ℝ} {B q : ℝ}

/-- All subset inequalities together recover the full cost restriction. -/
theorem menu_iff (hc : ∀ i, 0 ≤ c i) (hp : ∀ i, 0 ≤ p i) (hB : 0 ≤ B) :
    q ∈ menu c p B ↔ 0 ≤ q ∧ ∀ s : Finset I, 0 < ∑ i ∈ s, p i → q ≤ bound c p B s := by
  have lin (s : Finset I) :
      ∑ i ∈ s, p i * (q - c i) = q * (∑ i ∈ s, p i) - ∑ i ∈ s, p i * c i := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, mul_comm q]
  constructor
  · rintro ⟨hq, h⟩
    refine ⟨hq, fun s hs ↦ ?_⟩
    rw [bound, le_div_iff₀ hs, ← sub_le_iff_le_add, ← lin]
    apply le_trans _ h
    refine le_trans (Finset.sum_le_sum (s := s) (fun i _ ↦
      mul_le_mul_of_nonneg_left (le_max_right 0 (q - c i)) (hp i))) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      fun i _ _ ↦ mul_nonneg (hp i) (le_max_left _ _)
  · rintro ⟨hq, h⟩
    let s := Finset.univ.filter (fun i ↦ c i < q)
    have he : ∑ i, p i * max 0 (q - c i) = ∑ i ∈ s, p i * (q - c i) := by
      unfold s
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs with k
      · rw [max_eq_right (sub_nonneg.mpr k.le)]
      · rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt k)), mul_zero]
    refine ⟨hq, ?_⟩
    rw [he, lin, sub_le_iff_le_add]
    rcases lt_or_ge 0 (∑ i ∈ s, p i) with hpos | hz
    · exact (le_div_iff₀ hpos).mp (h s hpos)
    · exact (mul_nonpos_of_nonneg_of_nonpos hq hz).trans
        (add_nonneg hB (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (hc i)))

/-- A minimizing subset supplies both a feasible output and an upper certificate. -/
theorem exists_binding (hc : ∀ i, 0 ≤ c i) (hp : ∀ i, 0 ≤ p i) (hB : 0 ≤ B)
    (ht : 0 < ∑ i, p i) :
    ∃ s : Finset I, 0 < ∑ i ∈ s, p i ∧
      bound c p B s ∈ Choice.maximizers (Preference.ofUtility id) (menu c p B) := by
  let D := Finset.univ.powerset.filter (fun s : Finset I ↦ 0 < ∑ i ∈ s, p i)
  have mem (s : Finset I) : s ∈ D ↔ 0 < ∑ i ∈ s, p i := by simp [D]
  obtain ⟨s, hs, h⟩ := Finset.exists_min_image D (bound c p B)
    ⟨Finset.univ, (mem _).mpr ht⟩
  have hpos := (mem s).mp hs
  refine ⟨s, hpos, ?_⟩
  rw [Choice.mem_maximizers_ofUtility]
  exact ⟨(menu_iff hc hp hB).mpr ⟨div_nonneg (add_nonneg hB
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (hc i))) hpos.le,
    fun t ht ↦ h t ((mem t).mpr ht)⟩, fun _ hy ↦ ((menu_iff hc hp hB).mp hy).2 s hpos⟩

/-- Free capacity additions leave every nonnegative target affordable. -/
theorem free (c : I → ℝ) (hp : ∀ i, p i = 0) (hB : 0 ≤ B) :
    menu c p B = Set.Ici 0 := by
  ext r
  simp [menu, hp, hB]

/-- A binding subset gives a global bound on the extra output from any budget change. -/
theorem budget_change (hc : ∀ i, 0 ≤ c i) (hp : ∀ i, 0 ≤ p i)
    {D : ℝ} (hD : 0 ≤ D) (hq : q ∈ menu c p D) (s : Finset I)
    (hs : 0 < ∑ i ∈ s, p i) (B : ℝ) :
    q - bound c p B s ≤ (D - B) / ∑ i ∈ s, p i := by
  have h := ((menu_iff hc hp hD).mp hq).2 s hs
  apply le_trans (sub_le_sub h le_rfl)
  unfold bound
  rw [← sub_div]
  exact le_of_eq (congrArg (fun t ↦ t / ∑ i ∈ s, p i) (by ring))

end MathEconLibExamples.BudgetThroughput
