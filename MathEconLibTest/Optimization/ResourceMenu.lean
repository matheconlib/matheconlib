/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.ResourceMenu
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! # Resource menu signatures and sharpness for two resource limits -/

open MathEconLib.Optimization MathEconLib.Probability

namespace MathEconLibTest.Optimization.ResourceMenu

section

variable {X R : Type*} [Fintype X] [Fintype R] (P : ConstrainedProgram X R Empty)

example (d : FinDist X) (g : R → X → ℝ) (f : X → ℝ) :
    ∃ e : FinDist X, e.support ⊆ d.support ∧ e.support.card ≤ Fintype.card R + 1 ∧
      (∀ r, e.expect (g r) = d.expect (g r)) ∧ d.expect f ≤ e.expect f :=
  d.compress_moments g f

example (d : FinDist X) (hd : ∀ r, 0 ≤ d.expect (P.ineq r))
    {p : R → ℝ} {v : ℝ} (hp : ∀ r, 0 ≤ p r) (hv : ∀ i, P.lagrangian p Empty.elim i ≤ v) :
    d.expect P.objective ≤ v :=
  P.expect_le_resource_bound d hd hp hv

example (d : FinDist X) (hd : ∀ r, 0 ≤ d.expect (P.ineq r)) :
    ∃ e : FinDist X, ∃ p : R → ℝ, e.support.card ≤ Fintype.card R + 1 ∧
      (∀ r, 0 ≤ e.expect (P.ineq r)) ∧ (∀ r, 0 ≤ p r) ∧
      ∀ i, P.lagrangian p Empty.elim i ≤ e.expect P.objective :=
  P.sparse_resource_prices d hd

example {x : X} (hx : x ∈ P.solutions) :
    ∃ δ : ℝ, IsGreatest {z | ∃ d : FinDist X, (∀ r, 0 ≤ d.expect (P.ineq r)) ∧
        z = d.expect P.objective - P.objective x} δ ∧
      IsLeast {ε | ∃ p : R → ℝ, (∀ r, 0 ≤ p r) ∧ ∀ i,
        P.lagrangian p Empty.elim i ≤ P.objective x + ε} δ :=
  P.resource_menu_gap hx

end

/- Two jobs each earn one and use three units of their own resource. Idle earns zero.
At unit budgets, every lottery earning at least two thirds must use all three plans. -/
public noncomputable def jobs : ConstrainedProgram (Fin 3) Bool Empty where
  objective i := if i = 2 then 0 else 1
  ineq r i := if i = (if r then 1 else 0) then -2 else 1
  eq := Empty.elim

example (d : FinDist (Fin 3)) (hd : ∀ r, 0 ≤ d.expect (jobs.ineq r))
    (hv : 2 / 3 ≤ d.expect jobs.objective) : d.support.card = 3 := by
  have h₀ := hd false
  have h₁ := hd true
  have hs := d.sum_one
  norm_num [jobs, FinDist.expect_eq_sum, Fin.sum_univ_succ] at h₀ h₁ hv
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one] at hs
  norm_num at hs
  have hall : d.support = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    fin_cases i <;> norm_num <;> linarith
  rw [hall]
  simp

example : ∃ d : FinDist (Fin 3), (∀ r, 0 ≤ d.expect (jobs.ineq r)) ∧
    d.expect jobs.objective = 2 / 3 := by
  let d : FinDist (Fin 3) := ⟨fun _ ↦ 1 / 3, by constructor <;> norm_num [Fin.sum_univ_succ]⟩
  refine ⟨d, fun r ↦ ?_, ?_⟩
  · cases r <;> norm_num [jobs, FinDist.expect_eq_sum, Fin.sum_univ_succ, d, FinDist.pmf]
  · norm_num [jobs, FinDist.expect_eq_sum, Fin.sum_univ_succ, d, FinDist.pmf]

example (d : FinDist (Fin 3)) (hd : ∀ r, 0 ≤ d.expect (jobs.ineq r)) :
    d.expect jobs.objective ≤ 2 / 3 := by
  apply jobs.expect_le_resource_bound d hd (p := fun _ ↦ 1 / 3) (by norm_num)
  intro i
  fin_cases i <;> norm_num [jobs, ConstrainedProgram.lagrangian, Fintype.sum_bool]

end MathEconLibTest.Optimization.ResourceMenu
