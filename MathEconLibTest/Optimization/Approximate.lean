/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Public signatures for approximate optimality
-/

open MathEconLib.Optimization

namespace MathEconLibTest.Optimization.Approximate

variable {X I J : Type*} [Fintype I] [Fintype J] (P : ConstrainedProgram X I J)
  {x y z : X} {lam : I → ℝ} {mu : J → ℝ} {ε : ℝ}

example (lam : I → ℝ) (mu : J → ℝ) (x y : X) :
    P.objective y - P.objective x =
      P.lagrangian lam mu y - P.lagrangian lam mu x +
      (∑ i, lam i * (P.ineq i x - P.ineq i y)) + ∑ j, mu j * (P.eq j x - P.eq j y) :=
  P.objective_gap_eq lam mu x y

example {lam' : I → ℝ} {mu' : J → ℝ}
    {r : I → ℝ} {s : J → ℝ}
    (h : P.lagrangian lam mu y - P.lagrangian lam mu x ≤ ε)
    (hr : ∀ i, |lam' i - lam i| ≤ r i) (hs : ∀ j, |mu' j - mu j| ≤ s j) :
    P.lagrangian lam' mu' y - P.lagrangian lam' mu' x ≤
      ε + (∑ i, r i * |P.ineq i y - P.ineq i x|) + ∑ j, s j * |P.eq j y - P.eq j x| :=
  P.lagrangian_gap_le_of_price_error h hr hs

example {c d u v : I → ℝ} {w : J → ℝ}
    (h : P.lagrangian lam mu y - P.lagrangian lam mu x ≤ ε)
    (hc : ∀ i, max (lam i) 0 * P.ineq i x ≤ c i)
    (hd : ∀ i, -d i ≤ P.ineq i y) (hv : ∀ i, -v i ≤ P.ineq i x)
    (hu : ∀ i, lam i < 0 → P.ineq i y ≤ u i)
    (hw : ∀ j, |P.eq j x - P.eq j y| ≤ w j) :
    P.objective y - P.objective x ≤ ε +
      (∑ i, (c i + max (lam i) 0 * d i + max (-lam i) 0 * (u i + v i))) +
      ∑ j, |mu j| * w j :=
  P.objective_gap_le_of_approx h hc hd hv hu hw

example {c u v : I → ℝ} {w : J → ℝ} {R : ℝ}
    (hy : y ∈ P.feasible) (hr : P.objective x - P.objective z ≤ R)
    (h : P.lagrangian lam mu y - P.lagrangian lam mu x ≤ ε)
    (hc : ∀ i, max (lam i) 0 * P.ineq i x ≤ c i)
    (hv : ∀ i, -v i ≤ P.ineq i x) (hu : ∀ i, lam i < 0 → P.ineq i y ≤ u i)
    (hw : ∀ j, |P.eq j x| ≤ w j) :
    P.objective y - P.objective z ≤ ε +
      (∑ i, (c i + max (-lam i) 0 * (u i + v i))) + (∑ j, |mu j| * w j) + R :=
  P.objective_gap_le_after_repair hy hr h hc hv hu hw

example (hx : x ∈ P.feasible) (hy : y ∈ P.feasible)
    (hl : ∀ i, 0 ≤ lam i) (h : P.lagrangian lam mu y - P.lagrangian lam mu x ≤ ε) :
    P.objective y - P.objective x ≤ ε + ∑ i, lam i * P.ineq i x :=
  P.objective_gap_le_of_feasible hx hy hl h

end MathEconLibTest.Optimization.Approximate
