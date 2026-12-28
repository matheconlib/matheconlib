/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Ring

/-!
# Fishing rights coupled to restoration

The fleet can exercise up to Q rights, earning v per unit. Harvest x requires at least
d x verified habitat units. Restoration y costs c per unit and is capped at K.
Both choices are divisible. Zero harvest and zero restoration are feasible.

The effective catch limit is the smaller of the legal cap and the restoration limit
expressed in catch units. The sign of the margin after repair determines whether to use it.
-/

public section

namespace MathEconLib.Optimization.RestoredHarvest

variable {Q K d c v x y : ℝ}

/-- Both the legal cap and verified repair capacity constrain catch. -/
theorem harvest_le (hd : 0 < d) (hq : x ≤ Q) (hr : d * x ≤ y) (hk : y ≤ K) :
    x ≤ min Q (K / d) :=
  le_min hq ((le_div_iff₀ hd).2 (by rw [mul_comm]; exact hr.trans hk))

/-- Every catch up to the effective cap can be paired with exact repair. -/
theorem exact_repair_iff (hd : 0 < d) :
    x ≤ min Q (K / d) ↔ x ≤ Q ∧ d * x ≤ K := by
  rw [le_min_iff, le_div_iff₀ hd, mul_comm x d]

/-- Relative to full use with exact repair, the two losses are foregone net margin
and the cost of excess repair. The first term can be negative at a negative margin. -/
theorem profit_gap (Q K d c v x y : ℝ) :
    (v - c * d) * min Q (K / d) - (v * x - c * y) =
      (v - c * d) * (min Q (K / d) - x) + c * (y - d * x) := by
  ring

/-- With nonnegative net margin the fleet can exercise the effective quota and
repair exactly. At zero margin every feasible catch with exact repair ties. -/
theorem greatest_full (hq : 0 ≤ Q) (hk : 0 ≤ K) (hd : 0 < d) (hc : 0 ≤ c)
    (hm : 0 ≤ v - c * d) :
    IsGreatest {z : ℝ | ∃ x y : ℝ, 0 ≤ x ∧ x ≤ Q ∧ d * x ≤ y ∧ y ≤ K ∧
      v * x - c * y = z} ((v - c * d) * min Q (K / d)) := by
  let a := min Q (K / d)
  have ha : a ≤ Q ∧ d * a ≤ K := (exact_repair_iff (Q := Q) (K := K) hd).1 (le_refl a)
  refine ⟨⟨a, d * a, le_min hq (div_nonneg hk hd.le), ha.1, le_rfl, ha.2, ?_⟩, ?_⟩
  · unfold a
    ring
  · rintro _ ⟨x, y, _, hx, hr, hy, rfl⟩
    rw [← sub_nonneg, profit_gap Q K d c v x y]
    exact add_nonneg (mul_nonneg hm (sub_nonneg.mpr (harvest_le hd hx hr hy)))
      (mul_nonneg hc (sub_nonneg.mpr hr))

/-- With nonpositive net margin a moratorium attains maximum profit zero. -/
theorem greatest_idle (hq : 0 ≤ Q) (hk : 0 ≤ K) (hc : 0 ≤ c)
    (hm : v - c * d ≤ 0) :
    IsGreatest {z : ℝ | ∃ x y : ℝ, 0 ≤ x ∧ x ≤ Q ∧ d * x ≤ y ∧ y ≤ K ∧
      v * x - c * y = z} 0 := by
  refine ⟨⟨0, 0, le_rfl, hq, by simp, hk, by simp⟩, ?_⟩
  rintro _ ⟨x, y, hx, _, hr, _, rfl⟩
  exact sub_nonpos.mpr ((mul_le_mul_of_nonneg_right (sub_nonpos.mp hm) hx).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hr hc))

end MathEconLib.Optimization.RestoredHarvest
