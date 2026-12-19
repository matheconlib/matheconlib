/-
Copyright (c) 2026 Alexis Akira Toda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexis Akira Toda
-/
import MathEconLib.Optimization.LinearConstraints
import MathEconLibTest.Optimization.Basic

/-!
# KKT with linear constraints: the household corner, recovered by necessity

Utility `u x = 2 x₀ + x₁`, prices `(1, 1)` and wealth `1`. The corner `(1, 0)` solves the
program, so the affine KKT theorem gives multipliers there. Stationarity and complementary
slackness then force them to be budget multiplier `2` and nonnegativity multipliers `(0, 1)`:
the theorem recovers the multipliers that the MM1 test checks by hand.
-/

open MathEconLib.Optimization ConstrainedProgram

namespace MathEconLibTest.Optimization

/-- The coordinate functionals on `ℝ²`. -/
noncomputable abbrev coord (l : Fin 2) : StrongDual ℝ (Fin 2 → ℝ) :=
  ContinuousLinearMap.proj l

/-- Linear parts of the household's constraints. -/
noncomputable def budgetSlope : Option (Fin 2) → StrongDual ℝ (Fin 2 → ℝ)
  | none => -(coord 0 + coord 1)
  | some l => coord l

/-- Constant parts of the household's constraints. -/
def budgetConst : Option (Fin 2) → ℝ
  | none => 1
  | some _ => 0

theorem household_ineq (i : Option (Fin 2)) (x : Fin 2 → ℝ) :
    household.ineq i x = budgetSlope i x + budgetConst i := by
  rcases i with _ | l
  · simp [household, budgetSlope, budgetConst]
    ring
  · simp [household, budgetSlope, budgetConst]

theorem household_hasAffineConstraints : household.HasAffineConstraints :=
  ⟨fun i ↦ ⟨budgetSlope i, budgetConst i, household_ineq i⟩, fun j ↦ j.elim⟩

theorem hasFDerivAt_household (x : Fin 2 → ℝ) :
    HasFDerivAt household.objective (2 • coord 0 + coord 1) x := by
  have h : household.objective = ⇑(2 • coord 0 + coord 1) := by
    funext y
    simp [household]
  rw [h]
  exact ContinuousLinearMap.hasFDerivAt _

/-- The corner solves the household program (by Lagrangian sufficiency, from the MM1 test). -/
theorem corner_mem_solutions : corner ∈ household.solutions := by
  refine household.mem_solutions_of_isMaxOn_lagrangian (lam := lam) (mu := Empty.elim)
    corner_feasible (fun i ↦ ?_) (fun i ↦ ?_) (fun y _ ↦ ?_)
  · rcases i with _ | l <;> simp [lam]; split_ifs <;> norm_num
  · rcases i with _ | l
    · simp [lam, household, corner]
    · fin_cases l <;> simp [lam, household, corner]
  · simp [lagrangian_household]

/-- The affine KKT theorem gives multipliers at the corner, and they are the ones in Bo's worked
example: budget multiplier `2`, nonnegativity multipliers `(0, 1)`. -/
example : ∃ l : Option (Fin 2) → ℝ, ∃ m : Empty → ℝ, household.IsKKTPoint l m corner ∧
    l none = 2 ∧ l (some 0) = 0 ∧ l (some 1) = 1 := by
  obtain ⟨l, m, hl⟩ := household.mem_solutions_exists_isKKTPoint_of_affine
    household_hasAffineConstraints corner_mem_solutions (hasFDerivAt_household corner)
  -- Stationarity: the derivative of the Lagrangian vanishes.
  have hD := (hasFDerivAt_lagrangian_of_affine (c := Empty.elim) (e := Empty.elim)
    household_ineq (fun j ↦ j.elim) (hasFDerivAt_household corner) l m).unique hl.stationary
  have h0 := congrArg (· (Pi.single 0 1)) hD
  have h1 := congrArg (· (Pi.single 1 1)) hD
  simp [Fintype.sum_option, budgetSlope] at h0 h1
  -- Complementary slackness at `x₀ = 1 > 0` kills the first nonnegativity multiplier.
  have hcs : l (some 0) = 0 := by simpa [household, corner] using hl.complementary (some 0)
  refine ⟨l, m, hl, ?_, hcs, ?_⟩ <;> linarith

end MathEconLibTest.Optimization
