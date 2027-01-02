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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.BigOperators

/-!
# How much is extra freight capacity worth?

With fixed dispatches and deliveries, a dispatcher can check a solver's proposed shipment
and route rents without rerunning the solver. The same prices bound savings under any
replacement capacity table, including when a previously closed route opens.
Quantities are divisible and costs are linear. No existence of prices is assumed globally.
-/

@[expose] public section

namespace MathEconLibExamples.Freight

open MathEconLib MathEconLib.Preferences

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Total expenditure at per-unit rates. -/
def bill (rate x : I → J → ℝ) : ℝ := ∑ i, ∑ j, rate i j * x i j

/-- Every origin dispatches its supply and every destination receives its order.
A zero capacity forbids shipment on that route. -/
def feasible (s : I → ℝ) (d : J → ℝ) (k : I → J → ℝ) : Set (I → J → ℝ) :=
  {x | (∀ i, ∑ j, x i j = s i) ∧ (∀ j, ∑ i, x i j = d j) ∧
    ∀ i j, 0 ≤ x i j ∧ x i j ≤ k i j}

variable {s : I → ℝ} {d : J → ℝ} {k k' x y c r : I → J → ℝ}
  {u : I → ℝ} {v : J → ℝ}

/-- Origin and destination prices sum to at most cost plus rent, with equality on
used routes. Positive rent requires a full route. -/
structure Certificate (c k x r : I → J → ℝ) (u : I → ℝ) (v : J → ℝ) : Prop where
  /-- Capacity rents are nonnegative. -/
  rent : ∀ i j, 0 ≤ r i j
  /-- No route offers a strict improvement at these prices. -/
  price : ∀ i j, u i + v j ≤ c i j + r i j
  /-- Positive shipments have zero reduced cost. -/
  used : ∀ i j, 0 < x i j → u i + v j = c i j + r i j
  /-- Spare capacity earns zero rent. -/
  full : ∀ i j, 0 < r i j → x i j = k i j

private theorem margin_bill (hx : x ∈ feasible s d k) (u : I → ℝ) (v : J → ℝ) :
    bill (fun i j ↦ u i + v j) x = (∑ i, u i * s i) + ∑ j, v j * d j := by
  simp only [bill, add_mul, Finset.sum_add_distrib]
  congr 1
  · simp_rw [← Finset.mul_sum, hx.1]
  · rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hx.2.1]

/-- The old rents price an upper bound on savings for every feasible replacement plan.
The replacement need not be optimal and some capacities may even shrink. -/
theorem Certificate.savings_le (h : Certificate c k x r u v)
    (hx : x ∈ feasible s d k) (hy : y ∈ feasible s d k') :
    bill c x - bill c y ≤ bill r (fun i j ↦ k' i j - k i j) := by
  have hm := (margin_bill hx u v).trans (margin_bill hy u v).symm
  have aux : bill c x - bill c y ≤ bill r (fun i j ↦ k' i j - k i j) +
      (bill (fun i j ↦ u i + v j) x - bill (fun i j ↦ u i + v j) y) := by
    simp only [bill, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have he : (u i + v j) * x i j = (c i j + r i j) * x i j := by
      rcases (hx.2.2 i j).1.eq_or_lt with hz | hp
      · rw [← hz, mul_zero, mul_zero]
      · rw [h.used i j hp]
    have hr : r i j * k i j = r i j * x i j := by
      rcases (h.rent i j).eq_or_lt with hz | hp
      · rw [← hz, zero_mul, zero_mul]
      · rw [h.full i j hp]
    linarith only [he, hr, mul_le_mul_of_nonneg_right (h.price i j) (hy.2.2 i j).1,
      mul_le_mul_of_nonneg_left (hy.2.2 i j).2 (h.rent i j)]
  rwa [hm, sub_self, add_zero] at aux

/-- At unchanged capacity the certified plan maximizes negative freight expenditure. -/
theorem Certificate.mem_maximizers (h : Certificate c k x r u v) (hx : x ∈ feasible s d k) :
    x ∈ Choice.maximizers (Preference.ofUtility (fun z ↦ -bill c z)) (feasible s d k) := by
  refine (Choice.mem_maximizers_ofUtility _).2 ⟨hx, fun y hy ↦ neg_le_neg ?_⟩
  exact sub_nonpos.mp (by simpa [bill] using h.savings_le hx hy)

/-! ## Two depots

Each depot dispatches and receives one unit. Local delivery is free and each cross-haul
costs five. Local handling at the second depot is limited to t units. Each extra unit
there displaces *both* cross-hauls, until the entire order can be served locally.
-/

namespace TwoDepots

/-- Cross-haul tariff. -/
def rate (i j : Bool) : ℝ := if i = j then 0 else 5

/-- Only the second local route can bind. -/
def capacity (t : ℝ) (i j : Bool) : ℝ := if i && j then t else 2

/-- Serve t locally at each depot, exchanging the rest. -/
def plan (t : ℝ) (i j : Bool) : ℝ := if i = j then t else 1 - t

private def rent (i j : Bool) : ℝ := if i && j then 10 else 0

private def price (i : Bool) : ℝ := if i then 5 else 0

private theorem certified (t : ℝ) :
    Certificate rate (capacity t) (plan t) rent price price := by
  constructor <;> intro i j <;> cases i <;> cases j <;>
    norm_num [rate, capacity, plan, rent, price]

private theorem admissible {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    plan t ∈ feasible (fun _ ↦ 1) (fun _ ↦ 1) (capacity t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    cases i <;> simp [plan]
  · intro j
    cases j <;> simp [plan]
  · intro i j
    cases i <;> cases j <;> norm_num [plan, capacity] <;> (try constructor) <;> linarith

/-- An optimal plan for every handling limit from complete closure to full reopening. -/
theorem optimal {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    plan t ∈ Choice.maximizers (Preference.ofUtility (fun z ↦ -bill rate z))
      (feasible (fun _ ↦ 1) (fun _ ↦ 1) (capacity t)) :=
  (certified t).mem_maximizers (admissible ht ht')

/-- Reopening saves exactly ten per unit. No alternative plan can save more. -/
theorem sharp_savings {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    plan t ∈ feasible (fun _ ↦ 1) (fun _ ↦ 1) (capacity t) ∧
    bill rate (plan 0) - bill rate (plan t) = 10 * t ∧
      ∀ z ∈ feasible (fun _ ↦ 1) (fun _ ↦ 1) (capacity t),
        bill rate (plan 0) - bill rate z ≤ 10 * t := by
  refine ⟨admissible ht ht', ?_, ?_⟩
  · norm_num [bill, Fintype.sum_bool, rate, plan]
    linarith
  · intro z hz
    have h := (certified 0).savings_le (admissible le_rfl zero_le_one) hz
    simpa [bill, Fintype.sum_bool, rent, capacity] using h

end TwoDepots

end MathEconLibExamples.Freight
