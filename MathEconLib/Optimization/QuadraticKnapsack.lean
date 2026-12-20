/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.ForMathlib.Optimization.QuadraticKnapsack
public import MathEconLib.Optimization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic knapsack as a constrained program

Maximizing the negative quadratic cost under the original caps and total is equivalent
to minimizing the quadratic knapsack cost. The clipped allocation's cap multipliers are
`2 * (μ - η k * v k)`; the equality multiplier is `2 * μ` for the equality
`(∑ k, v k) - X = 0`. The exact loss identity proves Lagrangian maximality on the feasible set.
-/

@[expose] public section

namespace MathEconLib.Optimization.QuadraticKnapsack

open _root_.QuadraticKnapsack

variable {ι : Type*} [Fintype ι]

/-- Maximize the negative knapsack cost. Inequality indices from the left summand enforce
nonnegativity and those from the right summand enforce the cap. -/
def toConstrainedProgram (η c : ι → ℝ) (X : ℝ) : ConstrainedProgram (ι → ℝ) (ι ⊕ ι) Unit where
  objective v := -cost η v
  ineq
    | .inl k => fun v ↦ v k
    | .inr k => fun v ↦ c k - v k
  eq _ v := (∑ k, v k) - X

/-- The program's feasible allocations are exactly the quadratic knapsack's. -/
theorem mem_feasible_toConstrainedProgram_iff {η c v : ι → ℝ} {X : ℝ} :
    v ∈ (toConstrainedProgram η c X).feasible ↔ IsFeasible c X v := by
  simp [ConstrainedProgram.feasible, toConstrainedProgram, IsFeasible, Sum.forall,
    and_assoc, sub_eq_zero]

/-- The program represents all quadratic knapsack optima. -/
theorem isOptimal_iff_mem_solutions {η c v : ι → ℝ} {X : ℝ} :
    IsOptimal η c X v ↔ v ∈ (toConstrainedProgram η c X).solutions := by
  rw [isOptimal_iff_forall, ConstrainedProgram.mem_solutions_iff, isMaxOn_iff]
  simp only [mem_feasible_toConstrainedProgram_iff]
  simp [toConstrainedProgram]

private theorem clipped_cap_multiplier {η c μ : ℝ} (hη : 0 < η) :
    0 ≤ μ - η * min c (μ / η) ∧ (μ - η * min c (μ / η)) * (c - min c (μ / η)) = 0 := by
  have hmul : η * (μ / η) = μ := by field_simp
  rcases le_total c (μ / η) with h | h
  · rw [min_eq_left h]
    refine ⟨sub_nonneg.mpr ?_, by rw [sub_self, mul_zero]⟩
    exact (mul_le_mul_of_nonneg_left h hη.le).trans_eq hmul
  · rw [min_eq_right h, hmul, sub_self, zero_mul]
    exact ⟨le_rfl, rfl⟩

/-- The clipped allocation solves the program by Lagrangian maximality over the feasible set. -/
theorem clipped_mem_solutions {η c : ι → ℝ} {μ X : ℝ} (hη : ∀ k, 0 < η k)
    (hc : ∀ k, 0 ≤ c k) (hμ : 0 ≤ μ) (hX : ∑ k, clipped η c μ k = X) :
    clipped η c μ ∈ (toConstrainedProgram η c X).solutions := by
  let v := clipped η c μ
  let P := toConstrainedProgram η c X
  let lam : ι ⊕ ι → ℝ := Sum.elim (fun _ ↦ 0) (fun k ↦ 2 * (μ - η k * v k))
  let nu : Unit → ℝ := fun _ ↦ 2 * μ
  have hv : v ∈ P.feasible :=
    mem_feasible_toConstrainedProgram_iff.mpr (isFeasible_clipped hη hc hμ hX)
  have hlam : ∀ i, 0 ≤ lam i := by
    rintro (k | k)
    · exact le_rfl
    · exact mul_nonneg (by norm_num) (clipped_cap_multiplier (hη k)).1
  have hcomp : ∀ i, lam i * P.ineq i v = 0 := by
    rintro (k | k)
    · exact zero_mul _
    · change (2 * (μ - η k * v k)) * (c k - v k) = 0
      have hk : (μ - η k * v k) * (c k - v k) = 0 :=
        (clipped_cap_multiplier (c := c k) (μ := μ) (hη k)).2
      rw [mul_assoc, hk, mul_zero]
  have hLag (w : ι → ℝ) :
      P.lagrangian lam nu w = -cost η w + 2 * ∑ k, (μ - η k * v k) * (c k - w k) +
        (2 * μ) * ((∑ k, w k) - X) := by
    simp [P, lam, nu, toConstrainedProgram, ConstrainedProgram.lagrangian,
      Fintype.sum_sum_type, Finset.mul_sum, mul_assoc]
  refine P.mem_solutions_of_isMaxOn_lagrangian (mu := nu) hv hlam hcomp ?_
  intro w hw
  have hwX := (mem_feasible_toConstrainedProgram_iff.mp hw).2.2
  have hcost := cost_sub_cost_eq η v w μ (hwX.trans hX.symm)
  have hdiff :
      (∑ k, (μ - η k * v k) * (c k - w k)) - (∑ k, (μ - η k * v k) * (c k - v k)) =
        ∑ k, (μ - η k * v k) * (v k - w k) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hsq : 0 ≤ ∑ k, η k * (w k - v k) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hη k).le (sq_nonneg _)
  change P.lagrangian lam nu w ≤ P.lagrangian lam nu v
  have hvX : ∑ k, v k = X := hX
  rw [hLag, hLag, hwX, hvX]
  linarith

end MathEconLib.Optimization.QuadraticKnapsack
