/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Payoff bounds from imperfect Lagrangian calculations

In an MM1 maximization program, a solver reports a point `x`, prices `lam, mu` and a bound
on the Lagrangian advantage of a comparison `y`. The prices need not be optimal or even
dual feasible. An advantage bound must be checked for every plan one wishes to rule out.
A stationarity residual alone does not supply it.

* `lagrangian_gap_le_of_price_error` transfers an advantage bound between price vectors.
  Only differences in residuals matter, so a common constant cancels.
* `objective_gap_le_of_approx` separates the Lagrangian error, complementary slackness,
  allowed violations, wrong-sign prices and equality errors.
* `objective_gap_le_after_repair` compares a feasible alternative to an implemented plan
  given a bound on repair cost. No continuity or cheap repair is implicit.
* `objective_gap_le_of_feasible` handles two feasible plans and nonnegative inequality
  prices without any bounds on their residual ranges.

See the [MM1 design](https://github.com/matheconlib/matheconlib/issues/878) for the
maximization convention. All error budgets are in the units of the objective after pricing.
-/

@[expose] public section

namespace MathEconLib.Optimization.ConstrainedProgram

variable {X I J : Type*} [Fintype I] [Fintype J] (P : ConstrainedProgram X I J)
  {x y z : X} {lam : I → ℝ} {mu : J → ℝ} {ε : ℝ}

/-- Exact payoff accounting for arbitrary prices, including infeasible points. -/
theorem objective_gap_eq (lam : I → ℝ) (mu : J → ℝ) (x y : X) :
    P.objective y - P.objective x =
      P.lagrangian lam mu y - P.lagrangian lam mu x +
      (∑ i, lam i * (P.ineq i x - P.ineq i y)) + ∑ j, mu j * (P.eq j x - P.eq j y) := by
  simp only [lagrangian, mul_sub, Finset.sum_sub_distrib]
  ring

private theorem repricing_bound {K : Type*} [Fintype K] (p q e d : K → ℝ)
    (he : ∀ i, |q i - p i| ≤ e i) :
    (∑ i, q i * d i) - (∑ i, p i * d i) ≤ ∑ i, e i * |d i| := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← sub_mul]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (he i) (abs_nonneg _)

/-- Reprice the comparison with coordinatewise price error bounds. No sign or
feasibility assumptions are required on either price vector or plan. -/
theorem lagrangian_gap_le_of_price_error {lam' : I → ℝ} {mu' : J → ℝ}
    {r : I → ℝ} {s : J → ℝ}
    (h : P.lagrangian lam mu y - P.lagrangian lam mu x ≤ ε)
    (hr : ∀ i, |lam' i - lam i| ≤ r i) (hs : ∀ j, |mu' j - mu j| ≤ s j) :
    P.lagrangian lam' mu' y - P.lagrangian lam' mu' x ≤
      ε + (∑ i, r i * |P.ineq i y - P.ineq i x|) + ∑ j, s j * |P.eq j y - P.eq j x| := by
  have hi := repricing_bound lam lam' r (fun i ↦ P.ineq i y - P.ineq i x) hr
  have hj := repricing_bound mu mu' s (fun j ↦ P.eq j y - P.eq j x) hs
  simp only [lagrangian, mul_sub, Finset.sum_sub_distrib] at h hi hj ⊢
  linarith

private theorem price_term_le {p a b c d u v : ℝ} (hc : max p 0 * a ≤ c)
    (hd : -d ≤ b) (hv : -v ≤ a) (hu : p < 0 → b ≤ u) :
    p * (a - b) ≤ c + max p 0 * d + max (-p) 0 * (u + v) := by
  rcases le_or_gt 0 p with hp | hp
  · rw [max_eq_left hp] at hc
    rw [max_eq_left hp, max_eq_right (neg_nonpos.mpr hp)]
    linarith [mul_le_mul_of_nonneg_left hd hp]
  · rw [max_eq_right hp.le, zero_mul] at hc
    rw [max_eq_right hp.le, max_eq_left (neg_nonneg.mpr hp.le)]
    have hba : b - a ≤ u + v := by linarith [hu hp]
    linarith [mul_le_mul_of_nonneg_left hba (neg_nonneg.mpr hp.le)]

/-- If a comparison may violate an inequality by `d`, its positive price costs at most
that price times `d` in addition to priced slack `c` at the reported plan. For a negative
price only, bound the comparator's slack by `u` and the reported violation by `v`.
Equality errors are charged on the difference, so common errors cancel. -/
theorem objective_gap_le_of_approx {c d u v : I → ℝ} {w : J → ℝ}
    (h : P.lagrangian lam mu y - P.lagrangian lam mu x ≤ ε)
    (hc : ∀ i, max (lam i) 0 * P.ineq i x ≤ c i)
    (hd : ∀ i, -d i ≤ P.ineq i y) (hv : ∀ i, -v i ≤ P.ineq i x)
    (hu : ∀ i, lam i < 0 → P.ineq i y ≤ u i)
    (hw : ∀ j, |P.eq j x - P.eq j y| ≤ w j) :
    P.objective y - P.objective x ≤ ε +
      (∑ i, (c i + max (lam i) 0 * d i + max (-lam i) 0 * (u i + v i))) +
      ∑ j, |mu j| * w j := by
  rw [P.objective_gap_eq lam mu x y]
  refine add_le_add (add_le_add h (Finset.sum_le_sum fun i _ ↦
    price_term_le (hc i) (hd i) (hv i) (hu i))) (Finset.sum_le_sum fun j _ ↦ ?_)
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hw j) (abs_nonneg _)

/-- Compare a feasible benchmark `y` with a repair `z` of the solver output `x`.
The bound only needs the cost of moving to `z`. To report feasible regret, verify
`z ∈ P.feasible` separately. A violation tolerance by itself cannot bound repair cost. -/
theorem objective_gap_le_after_repair {c u v : I → ℝ} {w : J → ℝ} {R : ℝ}
    (hy : y ∈ P.feasible) (hr : P.objective x - P.objective z ≤ R)
    (h : P.lagrangian lam mu y - P.lagrangian lam mu x ≤ ε)
    (hc : ∀ i, max (lam i) 0 * P.ineq i x ≤ c i)
    (hv : ∀ i, -v i ≤ P.ineq i x) (hu : ∀ i, lam i < 0 → P.ineq i y ≤ u i)
    (hw : ∀ j, |P.eq j x| ≤ w j) :
    P.objective y - P.objective z ≤ ε +
      (∑ i, (c i + max (-lam i) 0 * (u i + v i))) + (∑ j, |mu j| * w j) + R := by
  have hb := P.objective_gap_le_of_approx (d := fun _ ↦ 0) (w := w) h hc
    (fun i ↦ by simpa using hy.1 i) hv hu (fun j ↦ by simpa [hy.2 j] using hw j)
  simp only [mul_zero, add_zero] at hb
  linarith

/-- In a feasible comparison only the Lagrangian error and the total priced slack
at the candidate remain. Equality multipliers are unrestricted. -/
theorem objective_gap_le_of_feasible (hx : x ∈ P.feasible) (hy : y ∈ P.feasible)
    (hl : ∀ i, 0 ≤ lam i) (h : P.lagrangian lam mu y - P.lagrangian lam mu x ≤ ε) :
    P.objective y - P.objective x ≤ ε + ∑ i, lam i * P.ineq i x := by
  have hb := P.objective_le_lagrangian mu hl hy
  simp only [lagrangian, hx.2, mul_zero, Finset.sum_const_zero, add_zero] at h hb
  linarith

end MathEconLib.Optimization.ConstrainedProgram
