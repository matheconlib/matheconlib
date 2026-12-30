/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

import MathEconLib.Probability.FinDist.HistoryMaximal
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-! # Finite history energy and maximal inequalities through the public import -/

noncomputable section

open MathEconLib.Probability FinDist History

namespace MathEconLibTest.Probability.HistoryMaximal

/-- The two signs in a symmetric increment. -/
public def sign (a : Bool) : ℝ := if a then 1 else -1

-- First draw is deterministic, the next is fair, and the third is fair only after true.
private def adaptive : History.Kernel Bool
  | 0, _ => FinDist.pure false
  | 1, _ => FinDist.uniform
  | 2, h => if h.2 then FinDist.uniform else FinDist.pure false
  | _ + 3, _ => FinDist.pure false

-- On the null prefix at time one, the increment deliberately lacks conditional centering.
private def inc : ∀ n, History Bool n → Bool → ℝ
  | 0, _, _ => 0
  | 1, h, a => if h.2 then 9 else 2 * sign a
  | 2, h, a => if h.2 then sign a else 0
  | _ + 3, _, _ => 0

private theorem null_prefix (u : PUnit) : (law adaptive 1) (u, true) = 0 := by
  change (law adaptive 0) u * (FinDist.pure false) true = _
  norm_num

private theorem centered : ∀ n h, h ∈ (law adaptive n).support → (adaptive n h).expect (inc n h) = 0
  | 0, h, _ => by
    change (adaptive 0 h).expect (fun _ ↦ (0 : ℝ)) = 0
    exact expect_const _ _
  | 1, (u, false), _ => by
    norm_num [adaptive, inc, sign, expect_eq_sum, Fintype.sum_bool, smul_eq_mul]
  | 1, (u, true), hh => by
    have hp := (Finset.mem_filter.mp hh).2
    rw [pmf_eq_coe, null_prefix] at hp
    exact (lt_irrefl _ hp).elim
  | 2, (h, false), _ => by
    change (adaptive 2 (h, false)).expect (fun _ ↦ (0 : ℝ)) = 0
    exact expect_const _ _
  | 2, (_, true), _ => by
    norm_num [adaptive, inc, sign, expect_eq_sum, Fintype.sum_bool, smul_eq_mul]
  | n + 3, h, _ => by
    change (adaptive (n + 3) h).expect (fun _ ↦ (0 : ℝ)) = 0
    exact expect_const _ _

example : (adaptive 1 (PUnit.unit, true)).expect (inc 1 (PUnit.unit, true)) = 9 := by
  change (adaptive 1 (PUnit.unit, true)).expect (fun _ ↦ (9 : ℝ)) = 9
  exact expect_const _ _

-- Conditional energy at time two depends on the preceding draw.
example (h : History Bool 1) (a : Bool) :
    (adaptive 2 (h, a)).expect (fun x ↦ ‖inc 2 (h, a) x‖ ^ 2) = if a then 1 else 0 := by
  cases a <;>
    norm_num [adaptive, inc, expect_eq_sum, Fintype.sum_bool, sign, Real.norm_eq_abs, smul_eq_mul]

private theorem energy_three :
    (law adaptive 3).expect (fun h ↦ ‖cumulative inc 3 h‖ ^ 2) = 9 / 2 := by
  rw [expect_norm_cumulative_sq_eq_sum adaptive inc centered]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [expect_law_succ adaptive 0, expect_law_succ adaptive 1, expect_law_succ adaptive 0]
  norm_num [adaptive, inc, sign, Real.norm_eq_abs, expect_pure, expect_const,
    expect_eq_sum, Fintype.sum_bool, smul_eq_mul]

open Classical in
example : (law adaptive 3).probEvent (reaches inc 3 3) ≤ 1 / 2 := by
  have h := probEvent_reaches_le adaptive inc centered (b := 3) (by norm_num) 3
  rw [energy_three] at h
  norm_num at h
  exact h

-- A single budget can tighten one prefix without changing other rounds.
private def budget : ∀ n, History Bool n → ℝ
  | 0, _ => 0
  | 1, _ => 5
  | 2, h => if h.2 then 1 else 0
  | _ + 3, _ => 0

private theorem budget_ok : ∀ n < 3, ∀ h ∈ (law adaptive n).support,
    (adaptive n h).expect (fun a ↦ ‖inc n h a‖ ^ 2) ≤ budget n h
  | 0, _, h, _ => by
    change (adaptive 0 h).expect (fun _ ↦ ‖(0 : ℝ)‖ ^ 2) ≤ 0
    simp [expect_const]
  | 1, _, (_, false), _ => by
    norm_num [adaptive, inc, budget, sign, expect_eq_sum, Fintype.sum_bool,
      Real.norm_eq_abs, smul_eq_mul]
  | 1, _, (u, true), hh => by
    have hp := (Finset.mem_filter.mp hh).2
    rw [pmf_eq_coe, null_prefix] at hp
    exact (lt_irrefl _ hp).elim
  | 2, _, (_, false), _ => by simp [adaptive, inc, budget, expect_const]
  | 2, _, (_, true), _ => by
    norm_num [adaptive, inc, budget, sign, expect_eq_sum, Fintype.sum_bool,
      Real.norm_eq_abs, smul_eq_mul]
  | n + 3, hlt, _, _ => by omega

example : (law adaptive 3).expect (fun h ↦ ‖cumulative inc 3 h‖ ^ 2) ≤ 11 / 2 := by
  refine (expect_norm_cumulative_sq_le_budget adaptive inc centered 3 budget budget_ok).trans ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [expect_law_succ adaptive 0, expect_law_succ adaptive 1, expect_law_succ adaptive 0]
  norm_num [adaptive, budget, expect_pure, expect_const, expect_eq_sum, Fintype.sum_bool,
    smul_eq_mul]

example : (law adaptive 0).expect (fun h ↦ ‖cumulative inc 0 h‖ ^ 2) = 0 := by
  simp [cumulative, expect_const]

open Classical in
example {b : ℝ} (hb : 0 < b) :
    (law adaptive 0).probEvent (reaches inc b 0) = 0 := by
  apply le_antisymm _ (probEvent_nonneg _ _)
  simpa [cumulative, expect_const] using probEvent_reaches_le adaptive inc centered hb 0

private def walk (n : ℕ) (_ : History Bool n) (a : Bool) : ℝ := sign a

-- The path +1, -1, +1 crosses, falls below the threshold, and crosses again.
example :
    cumulative walk 2 ((PUnit.unit, true), false) = 0 ∧
    cumulative walk 3 (((PUnit.unit, true), false), true) = 1 ∧
    cumulative (stopAt walk 1) 3 (((PUnit.unit, true), false), true) = 1 := by
  have hzero : PUnit.unit ∉ reaches walk 1 0 := by
    rintro ⟨t, ht, h⟩
    obtain rfl := Nat.eq_zero_of_le_zero ht
    norm_num [cumulative] at h
  have hone : (PUnit.unit, true) ∈ reaches walk 1 1 :=
    (reaches_succ walk 1 0 _ _).mpr (Or.inr (by norm_num [cumulative, walk, sign]))
  have htwo : ((PUnit.unit, true), false) ∈ reaches walk 1 2 :=
    (reaches_succ walk 1 1 _ _).mpr (Or.inl hone)
  refine ⟨by norm_num [cumulative, walk, sign], by norm_num [cumulative, walk, sign], ?_⟩
  change 0 + stopAt walk 1 0 PUnit.unit true + stopAt walk 1 1 (PUnit.unit, true) false +
    stopAt walk 1 2 ((PUnit.unit, true), false) true = 1
  rw [stopAt, ite_eq_right hzero, stopAt, ite_eq_left hone, stopAt, ite_eq_left htwo]
  norm_num [walk, sign]

end MathEconLibTest.Probability.HistoryMaximal
