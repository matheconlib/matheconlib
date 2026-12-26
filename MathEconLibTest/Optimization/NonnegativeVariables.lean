/-
Copyright (c) 2026 Alexis Akira Toda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexis Akira Toda
-/
import MathEconLib.Optimization.NonnegativeVariables
import MathEconLibTest.Optimization.LinearConstraints

/-!
# Dropping nonnegativity constraints: the household corner

The household of the MM1 and MM2 tests, written as a budget-only program plus `withNonneg`.
At the corner `(1, 0)` the reduced KKT conditions hold with budget multiplier `2`: the partial
derivative of the Lagrangian is `0` in the good that is bought and `-1` in the good that is not.
Conversely, the reduced conditions force the budget multiplier to be `2`.
-/

open MathEconLib.Optimization ConstrainedProgram

namespace MathEconLibTest.Optimization

/-- The household with only the budget constraint `1 - x₀ - x₁ ≥ 0`. -/
noncomputable def budgetOnly : ConstrainedProgram (Fin 2 → ℝ) Unit Empty where
  objective x := 2 * x 0 + x 1
  ineq _ x := 1 - (x 0 + x 1)
  eq := Empty.elim

theorem budgetOnly_ineq (i : Unit) (x : Fin 2 → ℝ) :
    budgetOnly.ineq i x = budgetSlope none x + budgetConst none := by
  simp [budgetOnly, budgetSlope, budgetConst]
  ring

theorem budgetOnly_hasAffineConstraints : budgetOnly.HasAffineConstraints :=
  ⟨fun i ↦ ⟨_, _, budgetOnly_ineq i⟩, fun j ↦ j.elim⟩

theorem hasFDerivAt_budgetOnly (x : Fin 2 → ℝ) :
    HasFDerivAt budgetOnly.objective (2 • coord 0 + coord 1) x :=
  hasFDerivAt_household x

/-- The partial derivatives of the budget-only Lagrangian with multiplier `l` are
`2 - l` and `1 - l`. -/
theorem fderiv_lagrangian_budgetOnly (l : Unit → ℝ) (x : Fin 2 → ℝ) (n : Fin 2) :
    fderiv ℝ (budgetOnly.lagrangian l Empty.elim) x (Pi.single n 1) =
      (if n = 0 then 2 else 1) - l () := by
  rw [(hasFDerivAt_lagrangian_of_affine (c := Empty.elim) (e := Empty.elim) budgetOnly_ineq
    (fun j ↦ j.elim) (hasFDerivAt_budgetOnly x) l Empty.elim).fderiv]
  fin_cases n <;> simp [budgetSlope] <;> ring

/-- The corner solves the household program written with `withNonneg`. -/
theorem corner_mem_solutions_withNonneg : corner ∈ budgetOnly.withNonneg.solutions := by
  refine budgetOnly.withNonneg.mem_solutions_of_isMaxOn_lagrangian
    (lam := Sum.elim (fun _ ↦ 2) ![0, 1]) (mu := Empty.elim) ?_ ?_ ?_ fun y _ ↦ ?_
  · refine (budgetOnly.mem_feasible_withNonneg_iff).2 ⟨⟨fun _ ↦ ?_, fun j ↦ j.elim⟩, fun n ↦ ?_⟩
    · simp [budgetOnly, corner]
    · fin_cases n <;> simp [corner]
  · rintro (i | n)
    · simp
    · fin_cases n <;> simp
  · rintro (i | n)
    · simp [budgetOnly, corner]
    · fin_cases n <;> simp [corner]
  · change budgetOnly.withNonneg.lagrangian _ _ y ≤ budgetOnly.withNonneg.lagrangian _ _ corner
    rw [lagrangian_withNonneg, lagrangian_withNonneg]
    simp [lagrangian, budgetOnly, corner, Fin.sum_univ_two]
    nlinarith

/-- The reduced KKT conditions hold at the corner with budget multiplier `2`. -/
example : budgetOnly.IsKKTPointNonneg (fun _ ↦ 2) Empty.elim corner where
  feasible := ⟨fun _ ↦ by simp [budgetOnly, corner], fun j ↦ j.elim⟩
  nonneg_coord n := by fin_cases n <;> simp [corner]
  differentiableAt := (hasFDerivAt_lagrangian_of_affine (c := Empty.elim) (e := Empty.elim)
    budgetOnly_ineq (fun j ↦ j.elim) (hasFDerivAt_budgetOnly corner) _ _).differentiableAt
  fderiv_single_nonpos n := by
    rw [fderiv_lagrangian_budgetOnly]
    fin_cases n <;> norm_num
  complementary_coord n := by
    rw [fderiv_lagrangian_budgetOnly]
    fin_cases n <;> simp [corner]
  nonneg _ := by norm_num
  complementary _ := by simp [budgetOnly, corner]

/-- By necessity, the corner has some reduced KKT multiplier, and it must be `2`. -/
example : ∃ l : Unit → ℝ, budgetOnly.IsKKTPointNonneg l Empty.elim corner ∧ l () = 2 := by
  obtain ⟨l, m, h⟩ := (budgetOnly.withNonneg.isLocalSolution_of_mem_solutions
    corner_mem_solutions_withNonneg).isKKTPointNonneg_of_affine budgetOnly_hasAffineConstraints
    (hasFDerivAt_budgetOnly corner)
  have hm : m = Empty.elim := funext fun j ↦ j.elim
  subst hm
  have h0 := h.complementary_coord 0
  rw [fderiv_lagrangian_budgetOnly] at h0
  refine ⟨l, h, ?_⟩
  simp [corner] at h0
  linarith

end MathEconLibTest.Optimization
