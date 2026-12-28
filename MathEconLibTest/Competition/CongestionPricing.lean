/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-!
# Congestion-pricing regression and public pins

The half-price two-route instance, including a zero-demand class, is checked from
`load_comparison` through `efficiency_bound`. New public declarations are pinned
through `import MathEconLib`.
-/

set_option linter.privateModule false

noncomputable section

open MathEconLib.Competition.CongestionPricing

private def useRoute (_ : Bool) (r e : Bool) : ℝ := if r = e then 1 else 0
private def routeX (i r : Bool) : ℝ := if i && r then 1 else 0
private def routeY (i r : Bool) : ℝ := if i then (if r then 3 / 4 else 1 / 4) else 0
private def queueSlope (e : Bool) : ℝ := if e then 1 else 0
private def queueIntercept (e : Bool) : ℝ := if e then 0 else 3 / 2
private def queueTheta (_ : Bool) : ℝ := 1 / 2

private theorem xload : load useRoute routeX = fun e ↦ if e then 1 else 0 := by
  funext e
  cases e <;> norm_num [load, useRoute, routeX, Fintype.sum_bool]

private theorem yload : load useRoute routeY = fun e ↦ if e then 3 / 4 else 1 / 4 := by
  funext e
  cases e <;> norm_num [load, useRoute, routeY, Fintype.sum_bool]

/-- Both classes use the same route set, but the false class has zero demand.
The public comparison and efficiency theorem give the attained 15/16 coefficient. -/
example :
    (15 / 16 : ℝ) * cost queueSlope queueIntercept (load useRoute routeX) ≤
      cost queueSlope queueIntercept (load useRoute routeY) ∧
    cost queueSlope queueIntercept (load useRoute routeY) =
      (15 / 16 : ℝ) * cost queueSlope queueIntercept (load useRoute routeX) := by
  have hc := load_comparison useRoute routeX routeY
    (quote queueSlope queueIntercept queueTheta (load useRoute routeX))
    (by intro i r; cases i <;> cases r <;> norm_num [routeY])
    (by intro i; cases i <;> norm_num [routeX, routeY, Fintype.sum_bool])
    (by
      intro i r hr s
      cases i <;> cases r <;> cases s <;>
        norm_num [routeX, quote, queueTheta, queueSlope, queueIntercept, xload,
          useRoute, Fintype.sum_bool] at *)
  have he := efficiency_bound queueSlope queueIntercept queueTheta
    (load useRoute routeX) (load useRoute routeY)
    (by intro e; cases e <;> norm_num [queueSlope])
    (by intro e; cases e <;> norm_num [queueIntercept])
    (by rw [xload]; intro e; cases e <;> norm_num)
    (δ := 1 / 2) (ε := 0)
    (by intro e; norm_num [queueTheta])
    (by simpa using hc)
  constructor
  · norm_num at he
    exact he
  · norm_num [xload, yload, cost, queueSlope, queueIntercept, Fintype.sum_bool]

/-! ## Signatures reachable from `import MathEconLib` -/

example {E I A : Type*} [Fintype E] [Fintype I] [Fintype A]
    (use : I → A → E → ℝ) (x y : I → A → ℝ) (q : E → ℝ) (η : I → ℝ)
    (hx : ∀ i r, 0 ≤ x i r) (hy : ∀ i r, 0 ≤ y i r)
    (hm : ∀ i, ∑ r, y i r = ∑ r, x i r)
    (h : ∀ i r, 0 < x i r → ∀ s,
      ∑ e, use i r e * q e ≤ (∑ e, use i s e * q e) + η i) :
    ∑ e, load use x e * q e ≤ (∑ e, load use y e * q e) +
      ∑ i, (∑ r, x i r) * η i :=
  load_approx_comparison use x y q η hx hy hm h

example {E I : Type*} [Fintype E] [Fintype I] {A : I → Type*} [∀ i, Fintype (A i)]
    (use : (i : I) → A i → E → ℝ) (x : (i : I) → A i → ℝ) (e : E) : ℝ :=
  classLoad use x e

example {E I : Type*} [Fintype E] [Fintype I] {A : I → Type*} [∀ i, Fintype (A i)]
    (use : (i : I) → A i → E → ℝ) (x y : (i : I) → A i → ℝ) (q : E → ℝ)
    (hy : ∀ i r, 0 ≤ y i r) (hm : ∀ i, ∑ r, y i r = ∑ r, x i r)
    (h : ∀ i r, 0 < x i r → ∀ s,
      ∑ e, use i r e * q e ≤ ∑ e, use i s e * q e) :
    ∑ e, classLoad use x e * q e ≤ ∑ e, classLoad use y e * q e :=
  classLoad_comparison use x y q hy hm h

example {E I : Type*} [Fintype E] [Fintype I] {A : I → Type*} [∀ i, Fintype (A i)]
    (use : (i : I) → A i → E → ℝ) (x y : (i : I) → A i → ℝ) (q : E → ℝ) (η : I → ℝ)
    (hx : ∀ i r, 0 ≤ x i r) (hy : ∀ i r, 0 ≤ y i r)
    (hm : ∀ i, ∑ r, y i r = ∑ r, x i r)
    (h : ∀ i r, 0 < x i r → ∀ s,
      ∑ e, use i r e * q e ≤ (∑ e, use i s e * q e) + η i) :
    ∑ e, classLoad use x e * q e ≤ (∑ e, classLoad use y e * q e) +
      ∑ i, (∑ r, x i r) * η i :=
  classLoad_approx_comparison use x y q η hx hy hm h

/-- Different route types are permitted, including an empty type of zero-demand routes.
Zero tolerance is the exact-choice corollary of the approximate comparison. -/
private def Routes : Bool → Type
  | true => Bool
  | false => Empty

private instance (i : Bool) : Fintype (Routes i) := by
  cases i <;> dsimp [Routes] <;> infer_instance

example (use : (i : Bool) → Routes i → Bool → ℝ)
    (x y : (i : Bool) → Routes i → ℝ) (q : Bool → ℝ)
    (hx : ∀ i r, 0 ≤ x i r) (hy : ∀ i r, 0 ≤ y i r)
    (hm : ∀ i, ∑ r, y i r = ∑ r, x i r)
    (h : ∀ i r, 0 < x i r → ∀ s, ∑ e, use i r e * q e ≤ ∑ e, use i s e * q e) :
    ∑ e, classLoad use x e * q e ≤ ∑ e, classLoad use y e * q e := by
  have hε := classLoad_approx_comparison use x y q (fun _ ↦ 0) hx hy hm
    (fun i r hr s ↦ by simpa using h i r hr s)
  simpa using hε
