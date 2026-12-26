/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Battery renewal under linear fade

An identical pack is installed after each service life. Cycle i earns a minus d times i
starting at zero. Replacement costs K per pack. Index k denotes a life of k+1 cycles.
The objective is undiscounted net return per cycle over repeated identical lives.
The technical limit is on the final cycle index. There is no resale or downtime.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.BatteryRenewal

open MathEconLib MathEconLib.Preferences

variable (a d K : ℝ)

/-- Average net margin for a pack retired just after cycle k. -/
def average (k : ℕ) : ℝ := a - d * k / 2 - K / (k + 1 : ℝ)

/-- Recover the objective from individual cycle margins and one replacement charge. -/
theorem accounting (k : ℕ) :
    average a d K k * (k + 1 : ℝ) =
      (∑ i ∈ Finset.range (k + 1), (a - d * i)) - K := by
  have h : (∑ i ∈ Finset.range (k + 1), (a - d * i)) =
      (a - d * k / 2) * (k + 1 : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      ring
  rw [h, average, sub_mul, div_mul_cancel₀ _ (by positivity)]

/-- Exact comparison of any two service lives after clearing positive denominators. -/
theorem compare_iff (i j : ℕ) :
    average a d K i ≤ average a d K j ↔
      (j - i : ℝ) * (2 * K - d * (i + 1 : ℝ) * (j + 1 : ℝ)) ≥ 0 := by
  unfold average
  have hi : 0 < (i + 1 : ℝ) := by positivity
  have hj : 0 < (j + 1 : ℝ) := by positivity
  field_simp
  constructor <;> intro h <;> linarith

/-- At a candidate retirement age, checking the previous and next feasible ages suffices.
The boundary tests are omitted at the shortest and longest permitted lives. -/
theorem optimal_iff (hd : 0 ≤ d) {k L : ℕ} (hk : k ≤ L) :
    k ∈ Choice.maximizers (Preference.ofUtility (average a d K)) (Set.Iic L) ↔
      (0 < k → d * k * (k + 1 : ℝ) ≤ 2 * K) ∧
      (k < L → 2 * K ≤ d * (k + 1 : ℝ) * (k + 2 : ℝ)) := by
  rw [Choice.mem_maximizers_ofUtility]
  constructor
  · rintro ⟨_, h⟩
    constructor
    · intro hp
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      have he := (compare_iff a d K j (j + 1)).mp (h (show j ∈ Set.Iic L from
        (Nat.le_succ j).trans hk))
      rw [Nat.cast_succ, add_sub_cancel_left, one_mul] at he
      rw [Nat.cast_succ]
      exact sub_nonneg.mp he
    · intro hp
      have he := (compare_iff a d K (k + 1) k).mp (h (show k + 1 ∈ Set.Iic L from hp))
      rw [Nat.cast_succ] at he
      linarith
  · rintro ⟨hl, hu⟩
    refine ⟨hk, fun j hj ↦ (compare_iff a d K j k).mpr ?_⟩
    change j ≤ L at hj
    rcases lt_trichotomy j k with h | h | h
    · have he : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
      apply mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h.le))
      exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he hd) (by positivity)).trans (hl (Nat.zero_lt_of_lt h)))
    · rw [h, sub_self, zero_mul]
    · have he : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
      apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h.le))
      apply sub_nonpos.mpr
      refine (hu (h.trans_le hj)).trans ?_
      rw [mul_assoc, mul_assoc, mul_comm ((j : ℝ) + 1)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (by linarith : (k : ℝ) + 2 ≤ j + 1) (by positivity)) hd

example : average 10 2 6 1 = 6 ∧ average 10 2 6 2 = 6 := by
  norm_num [average]

end MathEconLibExamples.BatteryRenewal
