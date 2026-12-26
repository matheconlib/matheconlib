/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.Perturbation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Constraint prices for water deliveries and screening

Two applications of the same finite perturbation bound. Both keep the objective and
technology fixed. The first changes a flow floor and a delivery target. The second
changes participation and truth-telling requirements for a fixed allocation rule.
All figures are synthetic. Neither comparison presumes an equilibrium response.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Optimization.Perturbation

open MathEconLib.Optimization ConstrainedProgram

/-- Diversion `d` and pumping `w` cost `d² + 3w²`. Of ten units of inflow, at least
four must remain. Half of pumping depletes the river. Deliveries must total eight. -/
def water : ConstrainedProgram (ℝ × ℝ) Unit Unit where
  objective x := -(x.1 ^ 2 + 3 * x.2 ^ 2)
  ineq _ x := 10 - x.1 - x.2 / 2 - 4
  eq _ x := x.1 + x.2 - 8

/-- Lowering the floor by `r` saves at most `32r` at fixed deliveries. Raising the
delivery target by `a` costs at least `40a` at a fixed floor. The joint bound keeps
the quadratic loss from moving away from the original mix. It even holds on the
relaxation allowing signed quantities, hence also for nonnegative withdrawals. -/
theorem water_cost_bound {d w r a : ℝ}
    (hf : 4 - r ≤ 10 - d - w / 2) (hd : d + w = 8 + a) :
    64 - 32 * r + 40 * a + (d - 4) ^ 2 + 3 * (w - 4) ^ 2 ≤ d ^ 2 + 3 * w ^ 2 := by
  have hL : water.lagrangian (fun _ ↦ 32) (fun _ ↦ 40) (d, w) =
      -64 - (d - 4) ^ 2 - 3 * (w - 4) ^ 2 := by
    simp [lagrangian, water]
    ring
  have h := water.objective_le_of_perturbation (fun _ ↦ r) (fun _ ↦ -a)
    (fun _ ↦ by norm_num) hL.le (fun _ ↦ by simp [water]; linarith)
    (fun _ ↦ by simp [water]; linarith)
  simp [water] at h
  linarith

/-- Delivery nine at the same floor costs exactly 117, attained at `(3,6)`.
Relative to the old cost of 64, the increase includes 13 beyond the linear price. -/
theorem ninth_unit :
    IsLeast ((fun x : ℝ × ℝ ↦ x.1 ^ 2 + 3 * x.2 ^ 2) ''
      {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ 4 ≤ 10 - x.1 - x.2 / 2 ∧ x.1 + x.2 = 9}) 117 := by
  constructor
  · exact ⟨(3, 6), by norm_num, by norm_num⟩
  · rintro _ ⟨⟨d, w⟩, ⟨_, _, hf, hd⟩, rfl⟩
    change 4 ≤ 10 - d - w / 2 at hf
    change d + w = 9 at hd
    have h := water_cost_bound (r := 0) (a := 1) (d := d) (w := w) (by linarith) (by linarith)
    change 117 ≤ d ^ 2 + 3 * w ^ 2
    linarith [sq_nonneg (w - 6), sq_nonneg (d - 3)]

/-- One buyer of each value 1 and 3. Reporting low buys probability 1/2 of service,
reporting high buys certainty. The two coordinates of `t` are the respective payments.
The first Boolean selects the high type and the second selects the incentive constraint
instead of participation. Outside utility is zero. -/
def screening : ConstrainedProgram (ℝ × ℝ) (Bool × Bool) Empty where
  objective t := t.1 + t.2
  ineq
    | (false, false) => fun t ↦ 1 / 2 - t.1
    | (false, true) => fun t ↦ (1 / 2 - t.1) - (1 - t.2)
    | (true, false) => fun t ↦ 3 - t.2
    | (true, true) => fun t ↦ (3 - t.2) - (3 / 2 - t.1)
  eq := Empty.elim

/-- Price low participation at two and high truth-telling at one. -/
def price : Bool × Bool → ℝ
  | (false, false) => 2
  | (true, true) => 1
  | _ => 0

/-- Allow deficits `a` in low participation and `b` in high truth-telling. -/
def allowance (a b : ℝ) : Bool × Bool → ℝ
  | (false, false) => a
  | (true, true) => b
  | _ => 0

/-- Every payment pair meeting the four adjusted constraints obeys this revenue bound. -/
theorem revenue_le {a b : ℝ} {t : ℝ × ℝ}
    (ht : ∀ i, 0 ≤ screening.ineq i t + allowance a b i) :
    screening.objective t ≤ 5 / 2 + 2 * a + b := by
  have hL : screening.lagrangian price Empty.elim t = 5 / 2 := by
    simp [lagrangian, screening, Fintype.sum_prod_type, price]
    ring
  have hprice : ∀ i, 0 ≤ price i := by
    rintro ⟨_ | _, _ | _⟩ <;> norm_num [price]
  have h := screening.objective_le_of_perturbation (allowance a b) Empty.elim hprice
    hL.le ht (fun j ↦ j.elim)
  simp [Fintype.sum_prod_type, price, allowance] at h
  linarith

/-- Exact revenue for all nonnegative allowances and even signed changes with `-1 ≤ b`.
High participation caps the high payment at three. Low truth-telling then caps the low
payment at 5/2. If `b < -1`, the two truth-telling constraints are inconsistent. -/
theorem revenue_isGreatest {a b : ℝ} (hb : -1 ≤ b) :
    IsGreatest (screening.objective '' {t | ∀ i, 0 ≤ screening.ineq i t + allowance a b i})
      (min (5 / 2 + 2 * a + b) (min (7 / 2 + a) (11 / 2))) := by
  have attain (l h : ℝ) (hl : l ≤ 1 / 2 + a) (hh : h ≤ 3)
      (hlh : l + 1 / 2 ≤ h) (hhl : h ≤ l + 3 / 2 + b) :
      l + h ∈ screening.objective '' {t | ∀ i, 0 ≤ screening.ineq i t + allowance a b i} := by
    refine ⟨(l, h), ?_, rfl⟩
    rintro ⟨_ | _, _ | _⟩ <;> simp [screening, allowance] <;> linarith
  constructor
  · by_cases ha : 2 ≤ a
    · rw [min_eq_right (show (11 : ℝ) / 2 ≤ 7 / 2 + a by linarith),
        min_eq_right (by linarith), show (11 : ℝ) / 2 = 5 / 2 + 3 by norm_num]
      apply attain <;> linarith
    rw [min_eq_left (show 7 / 2 + a ≤ 11 / 2 by linarith)]
    rcases le_total (a + b) 1 with hab | hab
    · rw [min_eq_left (by linarith), show 5 / 2 + 2 * a + b = (1 / 2 + a) + (2 + a + b) by ring]
      apply attain <;> linarith
    · rw [min_eq_right (by linarith), show 7 / 2 + a = (1 / 2 + a) + 3 by ring]
      apply attain <;> linarith
  · rintro _ ⟨t, ht, rfl⟩
    refine le_min (revenue_le ht) ?_
    have h₁ := ht (false, false)
    have h₂ := ht (false, true)
    have h₃ := ht (true, false)
    simp [screening, allowance] at h₁ h₂ h₃ ⊢
    constructor <;> linarith

end MathEconLib.Examples.Optimization.Perturbation
