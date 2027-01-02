/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Electricity dispatch at a single node

A system operator meets inelastic demand with divisible generation at constant marginal
cost. A supplied clearing price and dispatch certify all least-cost schedules, even with
ties or negative bids. Changing the load gives a bound on incremental system cost.
There are no start-up costs, losses, ramp limits or transmission constraints.
Existence of a clearing dispatch is a separate question.
-/

@[expose] public section

namespace MathEconLibExamples.Dispatch

open MathEconLib MathEconLib.Preferences

variable {G : Type*} [Fintype G]

/-- A feasible schedule respects the nameplate capacities and balances load. -/
def feasible (cap : G → ℝ) (load : ℝ) : Set (G → ℝ) :=
  {x | (∀ i, x i ∈ Set.Icc 0 (cap i)) ∧ ∑ i, x i = load}

/-- Total generation cost in the settlement period. -/
noncomputable def cost (c x : G → ℝ) : ℝ := ∑ i, c i * x i

/-- Units below price run at capacity and units above price stay off. -/
def Supports {ι : Type*} (c cap : ι → ℝ) (p : ℝ) (x : ι → ℝ) : Prop :=
  ∀ i, (c i < p → x i = cap i) ∧ (p < c i → x i = 0)

variable {c cap x y : G → ℝ} {p d e : ℝ}

/-- Subtract the cost of the load change at price `p` to isolate redispatch costs. -/
theorem cost_gap (c : G → ℝ) (p : ℝ) (hx : x ∈ feasible cap d) (hy : y ∈ feasible cap e) :
    cost c y - cost c x - p * (e - d) = ∑ i, (c i - p) * (y i - x i) := by
  rw [← hx.2, ← hy.2, ← Finset.sum_sub_distrib, Finset.mul_sum]
  unfold cost
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem unit_gap (hs : Supports c cap p x) (hy : y ∈ feasible cap e) (i : G) :
    0 ≤ (c i - p) * (y i - x i) := by
  rcases lt_trichotomy (c i) p with h | h | h
  · rw [(hs i).1 h]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.le) (sub_nonpos.mpr (hy.1 i).2)
  · rw [h, sub_self, zero_mul]
  · rw [(hs i).2 h, sub_zero]
    exact mul_nonneg (sub_nonneg.mpr h.le) (hy.1 i).1

/-- At the initial price, the bill for extra load is a lower bound on extra cost. -/
theorem price_mul_le_cost_sub (hx : x ∈ feasible cap d) (hs : Supports c cap p x)
    (hy : y ∈ feasible cap e) : p * (e - d) ≤ cost c y - cost c x := by
  rw [← sub_nonneg, cost_gap c p hx hy]
  exact Finset.sum_nonneg fun i _ ↦ unit_gap hs hy i

/-- Higher demand cannot clear at a lower price, even with nonunique prices. -/
theorem price_mono {q : ℝ} (hx : x ∈ feasible cap d) (hs : Supports c cap p x)
    (hy : y ∈ feasible cap e) (ht : Supports c cap q y) (h : d < e) : p ≤ q := by
  apply le_of_mul_le_mul_right _ (sub_pos.mpr h)
  linarith only [price_mul_le_cost_sub hx hs hy, price_mul_le_cost_sub hy ht hx]

/-- Given one supported schedule, the same price characterizes every cost minimizer. -/
theorem mem_maximizers_iff (hx : x ∈ feasible cap d) (hs : Supports c cap p x) :
    y ∈ Choice.maximizers (Preference.ofUtility fun z ↦ -cost c z) (feasible cap d) ↔
      y ∈ feasible cap d ∧ Supports c cap p y := by
  rw [Choice.mem_maximizers_ofUtility]
  constructor
  · rintro ⟨hy, hbest⟩
    have hb : -cost c x ≤ -cost c y := hbest hx
    have hz : ∑ i, (c i - p) * (y i - x i) = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun i _ ↦ unit_gap hs hy i)
      rw [← cost_gap c p hx hy, sub_self, mul_zero, sub_zero]
      exact sub_nonpos.mpr (neg_le_neg_iff.mp hb)
    refine ⟨hy, fun i ↦ ?_⟩
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ unit_gap hs hy j)).mp hz i
      (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi with h | h
    · simp [sub_eq_zero.mp h]
    · rw [sub_eq_zero.mp h]
      exact hs i
  · rintro ⟨hy, ht⟩
    refine ⟨hy, fun z hz ↦ neg_le_neg ?_⟩
    simpa using price_mul_le_cost_sub hy ht hz

/-- At price 50 the cheap unit is full and the marginal unit supplies the last 2 MWh. -/
example : (fun i : Bool ↦ if i then (4 : ℝ) else 2) ∈ Choice.maximizers
    (Preference.ofUtility fun z ↦ -cost (fun i ↦ if i then 20 else 50) z)
      (feasible (fun _ ↦ 4) 6) := by
  let x : Bool → ℝ := fun i ↦ if i then 4 else 2
  have hx : x ∈ feasible (fun _ ↦ 4) 6 := by
    constructor
    · intro i
      cases i <;> norm_num [x]
    · norm_num [x, show (Finset.univ : Finset Bool) = {true, false} by decide]
  have hs : Supports (fun i ↦ if i then 20 else 50) (fun _ ↦ 4) 50 x := by
    intro i
    cases i <;> norm_num [x]
  exact (mem_maximizers_iff hx hs).mpr ⟨hx, hs⟩

/-- At the same load, two distinct prices can support the same full unit. -/
example : (fun _ : Unit ↦ (1 : ℝ)) ∈ feasible (fun _ ↦ 1) 1 ∧
    ∀ p : ℝ, -3 ≤ p → Supports (fun _ : Unit ↦ -3) (fun _ ↦ 1) p (fun _ ↦ 1) := by
  refine ⟨by simp [feasible], fun p hp i ↦ ⟨fun _ ↦ rfl, fun h ↦ (hp.not_gt h).elim⟩⟩

end MathEconLibExamples.Dispatch
