/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Choosing an integer production lot

A plant chooses a batch size between a minimum run and a capacity limit. With steady demand,
instantaneous replenishment and no shortages, let `a` be demand per period times setup cost
and `b` half the holding cost per unit per period. Average inventory is half a batch.
We omit costs independent of batch size. Only feasible positive sizes have economic meaning.

Following Ford W. Harris (1913),
[How Many Parts to Make at Once](https://doi.org/10.1287/opre.38.6.947),
reprinted in *Operations Research* 38(6), 947–950 (1990),
we take the setup and carrying cost objective as given. We adapt it to a bounded integer menu.
`mem_maximizers_iff` tests global optimality using at most two product comparisons.
`cost_gap` prices any alternative, including a tie. No continuous relaxation is needed.
-/

@[expose] public section

namespace MathEconLib.Examples.Choice.ProductionLot

open MathEconLib.Choice MathEconLib.Preferences

/-- Setup and holding cost per period for a lot of size `q`. -/
noncomputable def cost (a b : ℝ) (q : ℕ) : ℝ := a / q + b * q

variable {a b : ℝ} {q r lo hi : ℕ}

/-- Exact extra cost of switching from `q` to `r`, scaled by the positive product of sizes. -/
theorem cost_gap (a b : ℝ) (hq : 0 < q) (hr : 0 < r) :
    (cost a b r - cost a b q) * (q * (r : ℝ)) =
      ((r : ℝ) - q) * (b * q * r - a) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  unfold cost
  field_simp
  ring

private theorem compare_cost (hq : 0 < q) (hr : 0 < r) :
    cost a b q ≤ cost a b r ↔ 0 ≤ ((r : ℝ) - q) * (b * q * r - a) := by
  rw [← cost_gap a b hq hr, mul_nonneg_iff_of_pos_right (by positivity), sub_nonneg]

/-- A nonempty finite menu attains, even when setup or holding cost vanishes. -/
theorem exists_optimal (a b : ℝ) (h : lo ≤ hi) :
    (maximizers (Preference.ofUtility fun n ↦ -cost a b n) (Set.Icc lo hi)).Nonempty :=
  maximizers_nonempty_of_finite (CompletePreference.ofUtility fun n ↦ -cost a b n)
    (Set.finite_Icc lo hi) ⟨lo, le_rfl, h⟩

/-- The lower and upper tests apply only when the respective neighbor is feasible.
Weak inequalities retain both sizes at an indifference threshold. -/
theorem mem_maximizers_iff (hl : 0 < lo) (hb : 0 ≤ b) :
    q ∈ maximizers (Preference.ofUtility fun n ↦ -cost a b n) (Set.Icc lo hi) ↔
      q ∈ Set.Icc lo hi ∧
      (lo < q → b * q * ((q : ℝ) - 1) ≤ a) ∧
      (q < hi → a ≤ b * q * ((q : ℝ) + 1)) := by
  rw [mem_maximizers_ofUtility]
  refine and_congr_right fun hq ↦ ?_
  have hp := hl.trans_le hq.1
  constructor
  · intro h
    constructor
    · intro hlt
      have hm : q - 1 ∈ Set.Icc lo hi := ⟨by omega, (Nat.sub_le _ _).trans hq.2⟩
      have hc : cost a b q ≤ cost a b (q - 1) := neg_le_neg_iff.mp (h hm)
      rw [compare_cost hp (hl.trans_le hm.1), Nat.cast_sub hp, Nat.cast_one] at hc
      linarith
    · intro hlt
      have hm : q + 1 ∈ Set.Icc lo hi := ⟨hq.1.trans (Nat.le_succ _), hlt⟩
      have hc : cost a b q ≤ cost a b (q + 1) := neg_le_neg_iff.mp (h hm)
      rw [compare_cost hp (hl.trans_le hm.1), Nat.cast_add, Nat.cast_one] at hc
      linarith
  · rintro ⟨hdown, hup⟩ r hr
    apply neg_le_neg
    rw [compare_cost hp (hl.trans_le hr.1)]
    have hw : 0 ≤ b * q := mul_nonneg hb (Nat.cast_nonneg _)
    rcases lt_trichotomy r q with h | h | h
    · have hs : (r : ℝ) + 1 ≤ q := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
        (sub_nonpos.mpr ((mul_le_mul_of_nonneg_left (by linarith : (r : ℝ) ≤ q - 1)
          hw).trans (hdown (hr.1.trans_lt h))))
    · simp [h]
    · have hs : (q : ℝ) + 1 ≤ r := by exact_mod_cast h
      exact mul_nonneg (by linarith) (sub_nonneg.mpr
        ((hup (h.trans_le hr.2)).trans (mul_le_mul_of_nonneg_left hs hw)))

/-- Raising setup expenditure at fixed holding cost orders every pair of optimal choices,
even if one of the two problems has ties. -/
theorem optimal_mono {a' : ℝ} (hl : 0 < lo) (ha : a < a')
    (hq : q ∈ maximizers (Preference.ofUtility fun n ↦ -cost a b n) (Set.Icc lo hi))
    (hr : r ∈ maximizers (Preference.ofUtility fun n ↦ -cost a' b n) (Set.Icc lo hi)) :
    q ≤ r := by
  rw [mem_maximizers_ofUtility] at hq hr
  have hp := hl.trans_le hq.1.1
  have ht := hl.trans_le hr.1.1
  have h₁ := (compare_cost hp ht).mp (neg_le_neg_iff.mp (hq.2 hr.1))
  have h₂ := (compare_cost ht hp).mp (neg_le_neg_iff.mp (hr.2 hq.1))
  by_contra! h
  have hs : (r : ℝ) < q := by exact_mod_cast h
  linarith only [h₁, h₂, mul_pos (sub_pos.mpr hs) (sub_pos.mpr ha)]

/- At setup expenditure 20 and unit slope, 4 and 5 tie. Size 6 loses 1/3 per period. -/
example : ∀ q ∈ ({4, 5} : Set ℕ),
    q ∈ maximizers (Preference.ofUtility fun n ↦ -cost 20 1 n) (Set.Icc 1 10) := by
  intro q hq
  rw [mem_maximizers_iff (by decide) (by norm_num)]
  rcases hq with rfl | hq
  · norm_num [Set.mem_Icc]
  · change q = 5 at hq
    subst q
    norm_num [Set.mem_Icc]

example : cost 20 1 6 - cost 20 1 4 = 1 / 3 := by norm_num [cost]

/- A binding machine limit makes 3 optimal despite the cheaper infeasible lot of 4. -/
example : 3 ∈ maximizers (Preference.ofUtility fun n ↦ -cost 20 1 n) (Set.Icc 1 3) := by
  rw [mem_maximizers_iff (by decide) (by norm_num)]
  norm_num [Set.mem_Icc]

/- Some lot on the menu attains the minimum cost. -/
example : (maximizers (Preference.ofUtility fun n ↦ -cost 20 1 n) (Set.Icc 1 10)).Nonempty :=
  exists_optimal 20 1 (by decide)

/- Raising setup expenditure from 20 to 30 cannot shorten an optimal run. -/
example (r : ℕ) (hr : r ∈ maximizers (Preference.ofUtility fun n ↦ -cost 30 1 n) (Set.Icc 1 10)) :
    5 ≤ r := by
  refine optimal_mono (a := 20) (b := 1) (lo := 1) (hi := 10) (by decide) (by norm_num) ?_ hr
  rw [mem_maximizers_iff (by decide) (by norm_num)]
  norm_num [Set.mem_Icc]

end MathEconLib.Examples.Choice.ProductionLot
