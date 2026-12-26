/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Joint investment with two indivisible upgrades

Normalize incumbent profit to zero. The two single upgrades yield gross gains
x and y; installing both yields z before paying the same two fees. All four
options are available. The model permits signed operating gains.
-/

@[expose] public section

namespace MathEconLibExamples.JointInvestment

open MathEconLib MathEconLib.Preferences

/-- Profit relative to keeping the existing plant. -/
noncomputable def profit (x y z a b : ℝ) : Bool × Bool → ℝ
  | (false, false) => 0
  | (true, false) => x - a
  | (false, true) => y - b
  | (true, true) => z - a - b

variable {x y z a b : ℝ}

/-- Gross joint gain needed to match the best of the three outside options. -/
noncomputable def threshold (x y a b : ℝ) : ℝ :=
  a + b + max 0 (max (x - a) (y - b))

/-- Weak optimality retains ties with either standalone project or the incumbent. -/
theorem optimal_iff :
    (true, true) ∈ Choice.maximizers (Preference.ofUtility (profit x y z a b)) Set.univ ↔
      threshold x y a b ≤ z := by
  rw [Choice.mem_maximizers_ofUtility]
  unfold threshold
  rw [← le_sub_iff_add_le', max_le_iff, max_le_iff]
  constructor
  · rintro ⟨_, h⟩
    have h₀ : 0 ≤ z - a - b := h (Set.mem_univ (false, false))
    have h₁ : x - a ≤ z - a - b := h (Set.mem_univ (true, false))
    have h₂ : y - b ≤ z - a - b := h (Set.mem_univ (false, true))
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h, k, l⟩
    refine ⟨Set.mem_univ _, ?_⟩
    rintro ⟨i,j⟩ _
    change profit x y z a b (i,j) ≤ profit x y z a b (true,true)
    cases i <;> cases j <;> simp only [profit] <;> linarith

/-- Exact strict threshold for beating every alternative. -/
theorem strictly_best_iff :
    (∀ s, s ≠ (true, true) → profit x y z a b s < profit x y z a b (true, true)) ↔
      threshold x y a b < z := by
  unfold threshold
  rw [← lt_sub_iff_add_lt', max_lt_iff, max_lt_iff]
  constructor
  · intro h
    have h₀ : 0 < z - a - b := h (false, false) (by decide)
    have h₁ : x - a < z - a - b := h (true, false) (by decide)
    have h₂ : y - b < z - a - b := h (false, true) (by decide)
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h, k, l⟩ ⟨i,j⟩ hn
    cases i <;> cases j <;> simp_all only [profit, ne_eq, not_true_eq_false] <;> linarith

/-- Positive fees can make both singles strictly loss-making while the pair
earns a strict profit exactly above the sum of positive standalone gains. -/
theorem exists_fees_iff :
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ x < a ∧ y < b ∧ a + b < z) ↔
      max 0 x + max 0 y < z := by
  constructor
  · rintro ⟨a, b, ha, hb, hx, hy, hz⟩
    exact (add_lt_add (max_lt ha hx) (max_lt hb hy)).trans hz
  · intro h
    let d := (z - (max 0 x + max 0 y)) / 3
    have hd : 0 < d := by unfold d; linarith
    refine ⟨max 0 x + d, max 0 y + d, ?_, ?_, ?_, ?_, ?_⟩
    · exact add_pos_of_nonneg_of_pos (le_max_left _ _) hd
    · exact add_pos_of_nonneg_of_pos (le_max_left _ _) hd
    · exact (le_max_right _ _).trans_lt (lt_add_of_pos_right _ hd)
    · exact (le_max_right _ _).trans_lt (lt_add_of_pos_right _ hd)
    · unfold d
      linarith

/-- For equally binding stages at throughput t, upgrading either alone leaves
output unchanged. The smaller expansion sets the joint investment threshold. -/
theorem matched_stages (m t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let pay := profit (m * (min (t + u) t - t)) (m * (min t (t + v) - t))
      (m * (min (t + u) (t + v) - t)) a b
    (∀ s, s ≠ (true, true) → pay s < pay (true, true)) ↔ a + b < m * min u v := by
  dsimp only
  have he : min (t + u) (t + v) - t = min u v := by
    simp only [min_def]
    split_ifs <;> linarith
  rw [strictly_best_iff, min_eq_right (le_add_of_nonneg_right hu),
    min_eq_left (le_add_of_nonneg_right hv), sub_self, mul_zero, he, threshold,
    max_eq_left (max_le (sub_nonpos.mpr ha) (sub_nonpos.mpr hb)), add_zero]

/-- Joint profit is positive but a single project earns more. -/
example : 0 < profit 9 0 10 2 3 (true, true) ∧
    (true, true) ∉ Choice.maximizers (Preference.ofUtility (profit 9 0 10 2 3)) Set.univ := by
  rw [optimal_iff]
  norm_num [profit, threshold, max_def]

end MathEconLibExamples.JointInvestment
