/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLibExamples.Choice.ProductionLot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Production lots in fixed-size packs

A plant must produce in packs of `p` units, with a minimum run and a capacity limit both measured
in physical units. The feasible counts run from the minimum run rounded up to the capacity rounded
down, both measured in packs. In `ProductionLot.cost`, `a` is demand per period times setup cost
and `b` is half the holding cost per unit per period. For a lot of `k` packs, the coefficients
become `a / p` and `b * p`.

Adjacent comparisons determine all optimal counts, including ties. When capacity admits one
additional pack, the cost savings are the positive part of the cost difference between the old
and new largest feasible lots.
-/

@[expose] public section

namespace MathEconLib.Examples.Choice.ProductionLotPacks

open MathEconLib.Choice MathEconLib.Preferences
open ProductionLot (cost)

variable {a b : ℝ} {p minimum capacity capacity' j k q : ℕ}

/-- Feasible pack counts for a positive pack size `p`, a minimum run and a capacity limit. -/
def feasibleCounts (p minimum capacity : ℕ) : Set ℕ :=
  Set.Icc ((minimum + p - 1) / p) (capacity / p)

/-- The rounded count bounds are equivalent to satisfying the physical bounds. -/
theorem mem_feasibleCounts_iff (hp : 0 < p) :
    k ∈ feasibleCounts p minimum capacity ↔ minimum ≤ p * k ∧ p * k ≤ capacity := by
  change ((minimum + p - 1) / p ≤ k ∧ k ≤ capacity / p) ↔ _
  rw [← Nat.le_mul_iff_le_right hp, Nat.le_div_iff_mul_le hp, Nat.mul_comm k p]

/-- Two capacities with the same whole-pack limit admit the same pack counts. -/
theorem feasibleCounts_eq_of_div_eq (h : capacity / p = capacity' / p) :
    feasibleCounts p minimum capacity = feasibleCounts p minimum capacity' := by
  rw [feasibleCounts, feasibleCounts, h]

/-- Writing cost as a function of pack count scales the two cost coefficients. -/
theorem cost_mul_eq (a b : ℝ) (p k : ℕ) : cost a b (p * k) = cost (a / p) (b * p) k := by
  simp only [cost, Nat.cast_mul, div_div, mul_assoc]

private theorem minimumCount_pos (hp : 0 < p) (hminimum : 0 < minimum) :
    0 < (minimum + p - 1) / p := by
  by_contra! h
  have hzero := (Nat.le_mul_iff_le_right hp).2 h
  simp only [Nat.mul_zero] at hzero
  exact (not_le_of_gt hminimum) hzero

/-- Comparing a feasible count with each feasible adjacent count characterizes all optimal lots. -/
theorem mem_maximizers_iff (hp : 0 < p) (hminimum : 0 < minimum) (hb : 0 ≤ b) :
    k ∈ maximizers (Preference.ofUtility fun n ↦ -cost a b (p * n))
      (feasibleCounts p minimum capacity) ↔
      k ∈ feasibleCounts p minimum capacity ∧
      ((minimum + p - 1) / p < k → b * p * k * ((k : ℝ) - 1) ≤ a / p) ∧
      (k < capacity / p → a / p ≤ b * p * k * ((k : ℝ) + 1)) := by
  simpa only [cost_mul_eq, feasibleCounts] using
    (ProductionLot.mem_maximizers_iff (a := a / p) (q := k) (hi := capacity / p)
      (minimumCount_pos hp hminimum) (mul_nonneg hb (Nat.cast_nonneg p)))

/-- The per-period cost reduction from taking one extra pack at a positive lot size. -/
theorem cost_sub_cost_add (a b : ℝ) (hq : 0 < q) :
    cost a b q - cost a b (q + p) = a * p / (q * ((q : ℝ) + p)) - b * p := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hqp : (0 : ℝ) < (q : ℝ) + p := add_pos_of_pos_of_nonneg hq' (Nat.cast_nonneg p)
  simp only [cost, Nat.cast_add]
  field_simp [hq'.ne', hqp.ne']
  ring

private theorem cost_le_next_iff (hk : 0 < k) :
    cost a b (p * k) ≤ cost a b (p * (k + 1)) ↔ a / p ≤ b * p * k * ((k : ℝ) + 1) := by
  simp only [cost_mul_eq]
  have hgap := ProductionLot.cost_gap (r := k + 1) (a / p) (b * p) hk (Nat.succ_pos k)
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_mul] at hgap
  have hd : 0 < (k : ℝ) * ((k : ℝ) + 1) := by positivity
  rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_right hd, hgap, sub_nonneg]

private theorem cost_eq_of_optimal {S : Set ℕ}
    (hj : j ∈ maximizers (Preference.ofUtility fun n ↦ -cost a b (p * n)) S)
    (hk : k ∈ maximizers (Preference.ofUtility fun n ↦ -cost a b (p * n)) S) :
    cost a b (p * j) = cost a b (p * k) := by
  have h := indifferent_of_mem_maximizers _ hj hk
  exact le_antisymm (neg_le_neg_iff.mp h.2) (neg_le_neg_iff.mp h.1)

/-- When a capacity increase permits exactly one additional pack, the drop in optimized cost
is the positive part of the cost reduction from moving the previous largest lot `q` to `q + p`. -/
theorem optimal_cost_sub_of_div_eq_add_one (hp : 0 < p) (hminimum : 0 < minimum) (hb : 0 ≤ b)
    (hstep : capacity' / p = capacity / p + 1)
    (hj : j ∈ maximizers (Preference.ofUtility fun n ↦ -cost a b (p * n))
      (feasibleCounts p minimum capacity))
    (hk : k ∈ maximizers (Preference.ofUtility fun n ↦ -cost a b (p * n))
      (feasibleCounts p minimum capacity')) :
    let q := p * (capacity / p)
    cost a b (p * j) - cost a b (p * k) = max 0 (a * p / (q * ((q : ℝ) + p)) - b * p) := by
  let top := capacity / p
  have htop : (minimum + p - 1) / p ≤ top := hj.1.1.trans hj.1.2
  have htop_pos : 0 < top := (minimumCount_pos hp hminimum).trans_le htop
  have hnext : p * (top + 1) = p * top + p := by rw [Nat.mul_add, Nat.mul_one]
  change _ = max 0 (a * p / ((p * top : ℕ) * ((p * top : ℕ) + (p : ℝ))) - b * p)
  rw [← cost_sub_cost_add a b (Nat.mul_pos hp htop_pos), ← hnext]
  by_cases h : cost a b (p * top) ≤ cost a b (p * (top + 1))
  · -- The new lot is weakly more expensive, so an old optimum remains optimal.
    have hj' : j ∈ maximizers (Preference.ofUtility fun n ↦ -cost a b (p * n))
        (feasibleCounts p minimum capacity') := by
      rw [mem_maximizers_iff hp hminimum hb] at hj ⊢
      refine ⟨⟨hj.1.1, hstep ▸ hj.1.2.trans (Nat.le_succ _)⟩, hj.2.1, fun _ ↦ ?_⟩
      rcases lt_or_eq_of_le hj.1.2 with hjlt | hjeq
      · exact hj.2.2 hjlt
      · rw [hjeq]
        exact (cost_le_next_iff htop_pos).1 h
    rw [cost_eq_of_optimal hj' hk, sub_self, max_eq_left (sub_nonpos.mpr h)]
  · -- The new lot is cheaper, so each menu is optimized at its largest count.
    have hthreshold := le_of_lt (lt_of_not_ge ((cost_le_next_iff htop_pos).not.mp h))
    have htop_opt : top ∈ maximizers (Preference.ofUtility fun n ↦ -cost a b (p * n))
        (feasibleCounts p minimum capacity) := by
      rw [mem_maximizers_iff hp hminimum hb]
      refine ⟨⟨htop, le_rfl⟩, fun _ ↦ ?_, fun hlt ↦ (lt_irrefl _ hlt).elim⟩
      exact (mul_le_mul_of_nonneg_left (by linarith : (top : ℝ) - 1 ≤ (top : ℝ) + 1)
        (by positivity)).trans hthreshold
    have hnext_opt : top + 1 ∈ maximizers (Preference.ofUtility fun n ↦ -cost a b (p * n))
        (feasibleCounts p minimum capacity') := by
      rw [mem_maximizers_iff hp hminimum hb]
      refine ⟨⟨htop.trans (Nat.le_succ _), hstep.ge⟩, fun _ ↦ ?_, fun hlt ↦ ?_⟩
      · rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, mul_right_comm]
        exact hthreshold
      · exact (lt_irrefl _ (hstep ▸ hlt)).elim
    rw [cost_eq_of_optimal hj htop_opt, cost_eq_of_optimal hk hnext_opt,
      max_eq_right (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h)))]

/- With three-unit packs and minimum run 4, the old cap is 8. Raising it to 9 admits a tie
at setup expenditure 54 and cuts cost by one per period at setup expenditure 72. -/
example :
    (2 : ℕ) ∈ maximizers (Preference.ofUtility fun n ↦ -cost 54 1 (3 * n))
      (feasibleCounts 3 4 9) ∧
    (3 : ℕ) ∈ maximizers (Preference.ofUtility fun n ↦ -cost 54 1 (3 * n))
      (feasibleCounts 3 4 9) := by
  constructor <;>
    rw [mem_maximizers_iff (by decide) (by decide) (by norm_num)] <;>
    norm_num [feasibleCounts, Set.mem_Icc]

example : ∃ j k : ℕ,
    j ∈ maximizers (Preference.ofUtility fun n ↦ -cost 72 1 (3 * n)) (feasibleCounts 3 4 8) ∧
    k ∈ maximizers (Preference.ofUtility fun n ↦ -cost 72 1 (3 * n)) (feasibleCounts 3 4 9) ∧
    cost 72 1 (3 * j) - cost 72 1 (3 * k) = 1 := by
  have hj : (2 : ℕ) ∈ maximizers (Preference.ofUtility fun n ↦ -cost 72 1 (3 * n))
      (feasibleCounts 3 4 8) := by
    rw [mem_maximizers_iff (by decide) (by decide) (by norm_num)]
    norm_num [feasibleCounts, Set.mem_Icc]
  have hk : (3 : ℕ) ∈ maximizers (Preference.ofUtility fun n ↦ -cost 72 1 (3 * n))
      (feasibleCounts 3 4 9) := by
    rw [mem_maximizers_iff (by decide) (by decide) (by norm_num)]
    norm_num [feasibleCounts, Set.mem_Icc]
  refine ⟨2, 3, hj, hk, ?_⟩
  rw [optimal_cost_sub_of_div_eq_add_one (by decide) (by decide) (by norm_num) (by decide) hj hk]
  norm_num [max_def]

end MathEconLib.Examples.Choice.ProductionLotPacks
