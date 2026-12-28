/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-! Exercise the routing comparison through the physical-cost certificate. -/

set_option linter.privateModule false

noncomputable section

open MathEconLib.Competition.CongestionPricing

private def useRoute (_ : Bool) (r e : Bool) : ℝ := if r = e then 1 else 0
private def routeX (i r : Bool) : ℝ := if i && r then 1 else 0
private def routeY (i r : Bool) : ℝ := if i then (if r then 3 / 4 else 1 / 4) else 0
private def slope (e : Bool) : ℝ := if e then 1 else 0
private def intercept (e : Bool) : ℝ := if e then 0 else 3 / 2
private def theta (_ : Bool) : ℝ := 1 / 2

private theorem xload : load useRoute routeX = fun e ↦ if e then 1 else 0 := by
  funext e
  cases e <;> norm_num [load, useRoute, routeX, Fintype.sum_bool]

private theorem yload : load useRoute routeY = fun e ↦ if e then 3 / 4 else 1 / 4 := by
  funext e
  cases e <;> norm_num [load, useRoute, routeY, Fintype.sum_bool]

/-- Both classes use the same route set, but the false class has zero demand.
The public comparison and efficiency theorem give the attained 15/16 coefficient. -/
example :
    (15 / 16 : ℝ) * cost slope intercept (load useRoute routeX) ≤
      cost slope intercept (load useRoute routeY) ∧
    cost slope intercept (load useRoute routeY) =
      (15 / 16 : ℝ) * cost slope intercept (load useRoute routeX) := by
  have hc := load_comparison useRoute routeX routeY
    (quote slope intercept theta (load useRoute routeX))
    (by intro i r; cases i <;> cases r <;> norm_num [routeY])
    (by intro i; cases i <;> norm_num [routeX, routeY, Fintype.sum_bool])
    (by
      intro i r hr s
      cases i <;> cases r <;> cases s <;>
        norm_num [routeX, quote, theta, slope, intercept, xload, useRoute, Fintype.sum_bool] at *)
  have he := efficiency_bound slope intercept theta
    (load useRoute routeX) (load useRoute routeY)
    (by intro e; cases e <;> norm_num [slope])
    (by intro e; cases e <;> norm_num [intercept])
    (by rw [xload]; intro e; cases e <;> norm_num)
    (δ := 1 / 2) (ε := 0)
    (by intro e; norm_num [theta])
    (by simpa using hc)
  constructor
  · norm_num at he
    exact he
  · norm_num [xload, yload, cost, slope, intercept, Fintype.sum_bool]

/-- Different route types are permitted, including an empty type of zero-demand routes. -/
private def Routes : Bool → Type := fun i ↦ if i then Bool else Empty

private instance (i : Bool) : Fintype (Routes i) := by
  cases i <;> unfold Routes <;> infer_instance

example (use : (i : Bool) → Routes i → Bool → ℝ)
    (x y : (i : Bool) → Routes i → ℝ) (q : Bool → ℝ) (η : Bool → ℝ)
    (hx : ∀ i r, 0 ≤ x i r) (hy : ∀ i r, 0 ≤ y i r)
    (hm : ∀ i, ∑ r, y i r = ∑ r, x i r)
    (h : ∀ i r, 0 < x i r → ∀ s,
      ∑ e, use i r e * q e ≤ (∑ e, use i s e * q e) + η i) :
    ∑ e, classLoad use x e * q e ≤ (∑ e, classLoad use y e * q e) +
      ∑ i, (∑ r, x i r) * η i :=
  classLoad_approx_comparison use x y q η hx hy hm h
