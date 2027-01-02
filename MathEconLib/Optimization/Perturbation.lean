/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.Basic

import Mathlib.Tactic.Linarith

/-!
# Pricing finite changes in constraints

Fix the objective and a comparison domain `D`. Add `d i` to each inequality residual
and `e j` to each equality residual. Thus a positive `d i` relaxes an inequality.
For an equality `output - target = 0`, raising the target by one means `e j = -1`.

* `objective_le_of_perturbation` prices a single comparison using any upper bound
  on its Lagrangian, so an error allowance or a strict loss can be retained.
* `perturbation_bound_iff` characterizes the intercepts and slopes valid for **all**
  signed changes. The comparison domain may include points infeasible before the change.
* `perturbation_bound_iff_isMaxOn` specializes to a bound tight at a feasible point.
  It recovers complementary slackness and Lagrangian maximality on the comparison domain.

No convexity, differentiability, existence of multipliers or attainment in the changed
program is assumed. Restricting to the original feasible set can miss newly feasible
competitors. The tests include this failure and applications to water and screening.

## References

* [Constrained programs, MM1](https://github.com/matheconlib/matheconlib/issues/878).
* [Comparative statics and duality](https://github.com/matheconlib/matheconlib/issues/1031).
-/

@[expose] public section

namespace MathEconLib.Optimization.ConstrainedProgram

variable {X I J : Type*} [Fintype I] [Fintype J] (P : ConstrainedProgram X I J)
  {lam : I → ℝ} {mu : J → ℝ} {D : Set X} {B : ℝ}

/-- A Lagrangian upper bound prices a point satisfying the changed constraints.
One may take `B` to be a benchmark payoff plus a known optimization error. -/
theorem objective_le_of_perturbation (d : I → ℝ) (e : J → ℝ) {y : X}
    (hlam : ∀ i, 0 ≤ lam i) (hB : P.lagrangian lam mu y ≤ B)
    (hd : ∀ i, 0 ≤ P.ineq i y + d i) (he : ∀ j, P.eq j y + e j = 0) :
    P.objective y ≤ B + (∑ i, lam i * d i) + ∑ j, mu j * e j := by
  let Q : ConstrainedProgram X I J :=
    { P with ineq := fun i z ↦ P.ineq i z + d i, eq := fun j z ↦ P.eq j z + e j }
  have h := Q.objective_le_lagrangian mu hlam (x := y) ⟨hd, he⟩
  simp only [Q, lagrangian, mul_add, Finset.sum_add_distrib] at h hB
  linarith

/-- On a nonempty domain the uniform bound forces nonnegative inequality prices.
The intercept can be any upper bound on the Lagrangian over the domain. -/
theorem perturbation_bound_iff (hne : D.Nonempty) :
    (∀ (d : I → ℝ) (e : J → ℝ) (y : X), y ∈ D →
      (∀ i, 0 ≤ P.ineq i y + d i) → (∀ j, P.eq j y + e j = 0) →
      P.objective y ≤ B + (∑ i, lam i * d i) + ∑ j, mu j * e j) ↔
    (∀ i, 0 ≤ lam i) ∧ ∀ y ∈ D, P.lagrangian lam mu y ≤ B := by
  classical
  constructor
  · intro h
    -- At any point, make every constraint tight and then allow arbitrary extra slack.
    have slack (y : X) (hy : y ∈ D) (s : I → ℝ) (hs : ∀ i, 0 ≤ s i) :
        P.lagrangian lam mu y ≤ B + ∑ i, lam i * s i := by
      have ht := h (fun i ↦ s i - P.ineq i y) (fun j ↦ -P.eq j y) y hy
        (fun i ↦ by simpa using hs i) (fun j ↦ add_neg_cancel _)
      simp only [mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at ht
      unfold lagrangian
      linarith
    have hu (y : X) (hy : y ∈ D) : P.lagrangian lam mu y ≤ B := by
      simpa using slack y hy (fun _ ↦ 0) (fun _ ↦ le_rfl)
    refine ⟨fun i ↦ ?_, hu⟩
    obtain ⟨y, hy⟩ := hne
    by_contra! hi
    -- One negatively priced relaxation would erase the entire margin and one more unit.
    let t := (B - P.lagrangian lam mu y + 1) / (-lam i)
    have ht : 0 ≤ t := div_nonneg (by linarith [hu y hy]) (neg_nonneg.mpr hi.le)
    have hmul : t * (-lam i) = B - P.lagrangian lam mu y + 1 :=
      div_mul_cancel₀ _ (neg_pos.mpr hi).ne'
    have hh := slack y hy (fun k ↦ if i = k then t else 0)
      (fun k ↦ by split <;> simp [ht])
    simp [mul_ite] at hh
    linarith
  · rintro ⟨hl, hu⟩ d e y hy
    exact P.objective_le_of_perturbation d e hl (hu y hy)

/-- At a feasible anchor the exact price bound is equivalent to nonnegative inequality
multipliers, complementary slackness and maximizing the Lagrangian on `D`. -/
theorem perturbation_bound_iff_isMaxOn {x : X} (hx : x ∈ P.feasible) (hxD : x ∈ D) :
    (∀ (d : I → ℝ) (e : J → ℝ) (y : X), y ∈ D →
      (∀ i, 0 ≤ P.ineq i y + d i) → (∀ j, P.eq j y + e j = 0) →
      P.objective y ≤ P.objective x + (∑ i, lam i * d i) + ∑ j, mu j * e j) ↔
    (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i * P.ineq i x = 0) ∧
      IsMaxOn (P.lagrangian lam mu) D x := by
  rw [P.perturbation_bound_iff ⟨x, hxD⟩]
  constructor
  · rintro ⟨hl, hu⟩
    have ht := le_antisymm (hu x hxD) (P.objective_le_lagrangian mu hl hx)
    refine ⟨hl, ?_, fun y hy ↦ (hu y hy).trans_eq ht.symm⟩
    have hz : ∑ i, lam i * P.ineq i x = 0 := by
      simpa [lagrangian, hx.2] using ht
    exact fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ ↦ mul_nonneg (hl k) (hx.1 k))).mp hz i (Finset.mem_univ _)
  · rintro ⟨hl, hc, hm⟩
    exact ⟨hl, fun y hy ↦ (hm hy).trans_eq (P.lagrangian_eq_objective mu hc hx)⟩

end MathEconLib.Optimization.ConstrainedProgram
