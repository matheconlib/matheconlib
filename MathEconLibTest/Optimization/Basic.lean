/-
Copyright (c) 2026 Alexis Akira Toda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexis Akira Toda
-/
import MathEconLib.Optimization.Basic

/-!
# Constrained programs: a household corner solution

Utility `u x = 2 x₀ + x₁`, prices `(1, 1)` and wealth `1`, with constraints
`1 - x₀ - x₁ ≥ 0`, `x₀ ≥ 0` and `x₁ ≥ 0`. The corner `(1, 0)` is a KKT point with budget
multiplier `2` and nonnegativity multipliers `(0, 1)`. The Lagrangian is the constant `2`,
so the Lagrangian sufficiency lemma shows that the corner solves the program.
-/

open MathEconLib.Optimization ConstrainedProgram

namespace MathEconLibTest.Optimization

/-- The two-good household program; `none` indexes the budget constraint. -/
noncomputable def household : ConstrainedProgram (Fin 2 → ℝ) (Option (Fin 2)) Empty where
  objective x := 2 * x 0 + x 1
  ineq
    | none => fun x => 1 - (x 0 + x 1)
    | some l => fun x => x l
  eq := Empty.elim

/-- Budget multiplier `2`, nonnegativity multipliers `(0, 1)`. -/
def lam : Option (Fin 2) → ℝ
  | none => 2
  | some l => if l = 0 then 0 else 1

/-- The corner bundle `(1, 0)`. -/
def corner : Fin 2 → ℝ := ![1, 0]

theorem lagrangian_household (x : Fin 2 → ℝ) :
    household.lagrangian lam Empty.elim x = 2 := by
  simp [lagrangian, household, lam, Fintype.sum_option]
  ring

theorem corner_feasible : corner ∈ household.feasible := by
  refine ⟨fun i ↦ ?_, fun j ↦ j.elim⟩
  rcases i with _ | l
  · simp [household, corner]
  · fin_cases l <;> simp [household, corner]

example : household.IsKKTPoint lam Empty.elim corner where
  feasible := corner_feasible
  stationary := by
    have : household.lagrangian lam Empty.elim = fun _ ↦ 2 := funext lagrangian_household
    rw [this]
    exact hasFDerivAt_const _ _
  nonneg i := by rcases i with _ | l <;> simp [lam]; split_ifs <;> norm_num
  complementary i := by
    rcases i with _ | l
    · simp [lam, household, corner]
    · fin_cases l <;> simp [lam, household, corner]

/-- The corner solves the program, by Lagrangian sufficiency. -/
example : corner ∈ household.solutions := by
  refine household.mem_solutions_of_isMaxOn_lagrangian (lam := lam) (mu := Empty.elim)
    corner_feasible (fun i ↦ ?_) (fun i ↦ ?_) (fun y _ ↦ ?_)
  · rcases i with _ | l <;> simp [lam]; split_ifs <;> norm_num
  · rcases i with _ | l
    · simp [lam, household, corner]
    · fin_cases l <;> simp [lam, household, corner]
  · simp [lagrangian_household]

/-- Minimizing `x ↦ x 0` on the same feasible set is maximizing its negation. -/
example (x : Fin 2 → ℝ) :
    x ∈ (({ household with objective := fun y ↦ y 0 } :
        ConstrainedProgram (Fin 2 → ℝ) (Option (Fin 2)) Empty).mapObjective Neg.neg).solutions ↔
      x ∈ household.feasible ∧ IsMinOn (fun y : Fin 2 → ℝ ↦ y 0) household.feasible x :=
  mem_solutions_neg_iff _

end MathEconLibTest.Optimization
