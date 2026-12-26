/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Value
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A shared cleanup budget across launch dates

At date t a fraction ρ of inherited exposure persists. Launches add one exposure
unit apiece and removal subtracts one. Damage is quadratic in the resulting stock.
All monetary inputs are in present units, so generation weights can vary by date.
The nonrenewable budget counts units removed. Cleanup also incurs a real unit cost.

An exposure price includes current marginal damage and the surviving part of
next period's price. Charging it on launches and crediting it on removal, less a
scarcity rent for budget use, yields a sufficient certificate for a whole path.
The certificate can be conservative when the stock constraint binds.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Competition.OrbitalCongestion

open Finset MathEconLib.Choice

/-- Inputs over the planning horizon. Interpret retention as a fraction in [0,1]. -/
structure Economy where
  initial : ℝ
  retention : ℝ
  benefit : ℕ → ℝ → ℝ
  cost : ℕ → ℝ
  curvature : ℕ → ℝ

/-- Stock is measured before each date's decisions. -/
structure Plan where
  launch : ℕ → ℝ
  remove : ℕ → ℝ
  stock : ℕ → ℝ

variable (E : Economy) (n : ℕ) (B : ℝ)

/-- The same inventory of cleanup capacity serves all generations. -/
def used (x : Plan) : ℝ := ∑ t ∈ range n, x.remove t

/-- No plan can remove more than the available stock including new launches. -/
def feasible : Set Plan := {x | x.stock 0 = E.initial ∧ 0 ≤ E.initial ∧ used n x ≤ B ∧
  ∀ t < n, 0 ≤ x.launch t ∧ 0 ≤ x.remove t ∧ 0 ≤ x.stock (t+1) ∧
    x.stock (t+1) = E.retention * x.stock t + x.launch t - x.remove t}

/-- Net social return. Fees and credits are transfers. -/
def flow (x : Plan) (t : ℕ) : ℝ :=
  E.benefit t (x.launch t) - E.cost t * x.remove t - E.curvature t * x.stock (t+1)^2 / 2

/-- Total present welfare, with no damage charged beyond the last date. -/
def welfare (x : Plan) : ℝ := ∑ t ∈ range n, flow E x t

/-- The launch operator and cleanup provider face fixed prices. -/
structure Certificate (x : Plan) (p : ℕ → ℝ) (r : ℝ) : Prop where
  admissible : x ∈ feasible E n B
  rent : 0 ≤ r
  slack : r * (B - used n x) = 0
  terminal : p n = 0
  convex : ∀ t < n, 0 ≤ E.curvature t
  price : ∀ t < n, p t = E.curvature t * x.stock (t+1) + E.retention * p (t+1)
  launches : ∀ t < n, x.launch t ∈ ChoiceFunction.ofValue
    (fun z ↦ E.benefit t z - p t * z) (Set.Ici 0)
  cleanup : ∀ t < n, x.remove t ∈ ChoiceFunction.ofValue
    (fun z ↦ (p t - E.cost t - r) * z) (Set.Ici 0)

variable {E n B} {x y : Plan} {p : ℕ → ℝ} {r C : ℝ}

private theorem step (h : Certificate E n B x p r) (hy : y ∈ feasible E n C)
    (t : ℕ) (ht : t < n) :
    flow E y t - flow E x t - r * (y.remove t - x.remove t) +
      E.curvature t * (y.stock (t+1) - x.stock (t+1))^2 / 2 ≤
    E.retention * p (t+1) * (y.stock (t+1) - x.stock (t+1)) -
      E.retention * p t * (y.stock t - x.stock t) := by
  obtain ⟨hl, hm, _, ey⟩ := hy.2.2.2 t ht
  have ex := (h.admissible.2.2.2 t ht).2.2.2
  have ha := (ChoiceFunction.mem_ofValue _ |>.mp (h.launches t ht)).2 hl
  have hb := (ChoiceFunction.mem_ofValue _ |>.mp (h.cleanup t ht)).2 hm
  simp only [Set.mem_ofPred_eq] at ha hb
  unfold flow
  have hx := congrArg (fun z ↦ p t * z) ex
  have hy' := congrArg (fun z ↦ p t * z) ey
  have hp := congrArg (fun z ↦ z * (y.stock (t+1) - x.stock (t+1))) (h.price t ht)
  linarith only [ha, hb, hx, hy', hp]

/-- A budget change is worth at most its price at the certified plan. Different
stock paths also incur a quadratic loss, even if both plans use the full budget. -/
theorem budget_bound (h : Certificate E n B x p r) (hy : y ∈ feasible E n C) :
    welfare E n y - welfare E n x +
      (∑ t ∈ range n, E.curvature t * (y.stock (t+1) - x.stock (t+1))^2 / 2) ≤
    r * (C - B) := by
  have hs := sum_le_sum (s := range n) (fun t ht ↦ step h hy t (mem_range.mp ht))
  let f := fun t ↦ E.retention * p t * (y.stock t - x.stock t)
  have ht := sum_range_sub f n
  dsimp only [f] at ht
  rw [ht, h.terminal, hy.1, h.admissible.1] at hs
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at hs
  have hu := mul_le_mul_of_nonneg_left hy.2.2.1 h.rent
  have hc := h.slack
  unfold welfare
  unfold used at hu hc
  linarith only [hs, hu, hc]

/-- The certificate includes feasibility and compares against every feasible plan. -/
theorem optimal (h : Certificate E n B x p r) :
    x ∈ ChoiceFunction.ofValue (welfare E n) (feasible E n B) := by
  refine (ChoiceFunction.mem_ofValue _).2 ⟨h.admissible, fun y hy ↦ ?_⟩
  change welfare E n y ≤ welfare E n x
  have hs := sum_nonneg (s := range n) (fun t ht ↦
    div_nonneg (mul_nonneg (h.convex t (mem_range.mp ht))
      (sq_nonneg (y.stock (t+1) - x.stock (t+1)))) (by norm_num : (0 : ℝ) ≤ 2))
  linarith [budget_bound h hy]

/-- Any equally good feasible path must have the same stock at each date with
strictly positive damage curvature, even when decisions are tied. -/
theorem stock_unique (h : Certificate E n B x p r) (hy : y ∈ feasible E n B)
    (he : welfare E n y = welfare E n x) (t : ℕ) (ht : t < n) (hk : 0 < E.curvature t) :
    y.stock (t+1) = x.stock (t+1) := by
  have hs := single_le_sum
    (f := fun i ↦ E.curvature i * (y.stock (i+1) - x.stock (i+1))^2 / 2)
    (fun i hi ↦ div_nonneg (mul_nonneg (h.convex i (mem_range.mp hi))
      (sq_nonneg _)) (by norm_num)) (mem_range.mpr ht)
  by_contra hne
  have hp := mul_pos hk (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  linarith [budget_bound h hy]

/-- Two launch dates. Stock survives completely, and second-date damage has
half the present weight of first-date damage. -/
def exampleEconomy : Economy where
  initial := 0
  retention := 1
  benefit t z := (if t = 0 then 9 / 2 else 7 / 2) * z - z^2 / 2
  cost _ := 1 / 2
  curvature t := if t = 0 then 1 else 1 / 2

/-- Both schedules launch twice per date and remove one unit in total. -/
def schedule (early : Bool) : Plan where
  launch _ := 2
  remove t := if early then (if t = 0 then 1 else 0) else (if t = 1 then 1 else 0)
  stock t := if t = 0 then 0 else if t = 1 then (if early then 1 else 2) else 3

/-- Price the first date at 5/2, including 3/2 inherited by the second date. -/
def prices (t : ℕ) : ℝ := if t = 0 then 5 / 2 else if t = 1 then 3 / 2 else 0

private theorem schedules_feasible (early : Bool) :
    schedule early ∈ feasible exampleEconomy 2 1 := by
  refine ⟨rfl, le_rfl, ?_, ?_⟩
  · cases early <;> norm_num [used, sum_range_succ, schedule]
  · intro t ht
    interval_cases t <;> cases early <;> norm_num [schedule, exampleEconomy]

/-- Cleanup is scarce at the first date. The budget rent is two per unit. -/
theorem early_certificate :
    Certificate exampleEconomy 2 1 (schedule true) prices 2 := by
  refine ⟨schedules_feasible true, by norm_num, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · norm_num [used, sum_range_succ, schedule]
  · intro t ht
    interval_cases t <;> norm_num [exampleEconomy]
  · intro t ht
    interval_cases t <;> norm_num [prices, schedule, exampleEconomy]
  · intro t ht
    refine (ChoiceFunction.mem_ofValue _).2 ⟨by norm_num [schedule], fun z _ ↦ ?_⟩
    interval_cases t <;> norm_num [Set.mem_ofPred_eq, prices, schedule, exampleEconomy] <;>
      nlinarith [sq_nonneg (z - 2)]
  · intro t ht
    refine (ChoiceFunction.mem_ofValue _).2 ⟨?_, fun z (hz : 0 ≤ z) ↦ ?_⟩
    · interval_cases t <;> norm_num [schedule]
    · interval_cases t <;> norm_num [Set.mem_ofPred_eq, prices, schedule, exampleEconomy]
      linarith

/-- Delaying cleanup loses 3/2 despite identical launches, spending and terminal stock.
Early cleanup is optimal even against plans changing both launch quantities. -/
theorem delay_loss :
    schedule true ∈ ChoiceFunction.ofValue (welfare exampleEconomy 2)
      (feasible exampleEconomy 2 1) ∧
    schedule false ∈ feasible exampleEconomy 2 1 ∧
    welfare exampleEconomy 2 (schedule true) - welfare exampleEconomy 2 (schedule false) =
      3 / 2 := by
  refine ⟨optimal early_certificate, schedules_feasible false, ?_⟩
  norm_num [welfare, sum_range_succ, flow, schedule, exampleEconomy]

end MathEconLibExamples.Competition.OrbitalCongestion
