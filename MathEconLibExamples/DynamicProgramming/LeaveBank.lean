/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Saving a leave day for a future disruption

A worker observes the current loss before deciding whether to use one day of paid leave.
The continuation law is unchanged by the decision and unused leave expires. For policy
context see Maternity and Family Leave Policy (NBER WP 23069). This example models
short-term income replacement only.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability

namespace MathEconLibExamples.DynamicProgramming.LeaveBank

variable {α : Type*} [Fintype α] (d : FinDist α) (X : α → ℝ) (β : ℝ)

/-- Expected discounted losses avoided with n periods and k days remaining. -/
def leaveValue : ℕ → ℕ → ℝ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => d.expect fun i ↦
      max (X i + β * leaveValue n k) (β * leaveValue n (k + 1))

/-- Increment from adding one day to a bank of k days. -/
def marginal (n k : ℕ) : ℝ :=
  leaveValue d X β n (k + 1) - leaveValue d X β n k

/-- Spending a day is weakly optimal exactly at and above its continuation cost. -/
theorem use_day_iff (n k : ℕ) (x : ℝ) :
    β * leaveValue d X β n (k + 1) ≤ x + β * leaveValue d X β n k ↔
      β * marginal d X β n k ≤ x := by
  unfold marginal
  constructor <;> intro h <;> linarith

private theorem sandwich (x a b c : ℝ) (h : c - b ≤ b - a) :
    c - b ≤ max (x + b) c - max (x + a) b ∧
    max (x + b) c - max (x + a) b ≤ b - a := by
  constructor
  · rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    exact max_le (by linarith [le_max_left (x + b) c])
      (by linarith [le_max_right (x + b) c])
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left (x + a) b])
      (by linarith [le_max_right (x + a) b])

/-- The new increment lies between adjacent discounted increments of the shorter horizon. -/
theorem marginal_bounds (hb : 0 ≤ β) (n k : ℕ)
    (h : marginal d X β n (k + 1) ≤ marginal d X β n k) :
    β * marginal d X β n (k + 1) ≤ marginal d X β (n + 1) (k + 1) ∧
    marginal d X β (n + 1) (k + 1) ≤ β * marginal d X β n k := by
  have ht := mul_le_mul_of_nonneg_left h hb
  unfold marginal at ht ⊢
  rw [leaveValue, leaveValue, ← d.expect_sub]
  simp only [mul_sub] at ht ⊢
  constructor
  · rw [← d.expect_const (β * leaveValue d X β n (k + 1 + 1) -
      β * leaveValue d X β n (k + 1))]
    exact d.expect_mono _ _ fun i ↦ (sandwich (X i) _ _ _ ht).1
  · rw [← d.expect_const (β * leaveValue d X β n (k + 1) - β * leaveValue d X β n k)]
    exact d.expect_mono _ _ fun i ↦ (sandwich (X i) _ _ _ ht).2

private theorem first (n : ℕ) :
    β * marginal d X β n 0 ≤ marginal d X β (n + 1) 0 := by
  have hz : leaveValue d X β n 0 = 0 := by cases n <;> simp [leaveValue]
  unfold marginal
  rw [hz, sub_zero, leaveValue, leaveValue, sub_zero]
  exact (d.expect_const (β * leaveValue d X β n 1)).ge.trans
    (d.expect_mono _ _ fun i ↦ le_max_right _ _)

/-- More remaining leave weakly reduces the value of another day. -/
theorem marginal_antitone (hb : 0 ≤ β) (n : ℕ) : Antitone (marginal d X β n) := by
  induction n with
  | zero =>
    intro i j _
    simp [marginal, leaveValue]
  | succ n ih =>
    apply antitone_nat_of_succ_le
    intro k
    have hi := (marginal_bounds d X β hb n k (ih (Nat.le_succ k))).2
    apply hi.trans
    cases k with
    | zero => exact first d X β n
    | succ j => exact (marginal_bounds d X β hb n j (ih (Nat.le_succ j))).1

/-- Beyond the horizon, an extra day expires unused. -/
theorem marginal_zero (n k : ℕ) (h : n ≤ k) : marginal d X β n k = 0 := by
  induction n generalizing k with
  | zero => simp [marginal, leaveValue]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      have ha := sub_eq_zero.mp (show leaveValue d X β n (k + 1) -
        leaveValue d X β n k = 0 from ih k (by omega))
      have hb := sub_eq_zero.mp (show leaveValue d X β n (k + 2) -
        leaveValue d X β n (k + 1) = 0 from ih (k + 1) (by omega))
      unfold marginal
      rw [leaveValue, leaveValue, hb, ha, sub_self]

/-- Additional leave never reduces value, even if some observed payoffs are negative. -/
theorem marginal_nonneg (hb : 0 ≤ β) (n k : ℕ) : 0 ≤ marginal d X β n k := by
  have h := marginal_antitone d X β hb n (Nat.le_add_right k n)
  rw [marginal_zero d X β n (k + n) (by omega)] at h
  exact h

end MathEconLibExamples.DynamicProgramming.LeaveBank
