/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.FiniteMenu
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Finite-menu signatures and a nonuniform machine schedule -/

open MathEconLib.Optimization MathEconLib.Probability

namespace MathEconLibTest.Optimization.FiniteMenu

section

variable {X : Type*} [Fintype X] (P : ConstrainedProgram X Unit Empty)

example (d : FinDist X) (hd : 0 ≤ d.expect (P.ineq ()))
    {p v : ℝ} (hp : 0 ≤ p) (h : ∀ y, P.lagrangian (fun _ ↦ p) Empty.elim y ≤ v) :
    d.expect P.objective ≤ v :=
  P.expect_le_of_menu_bound d hd hp h

example [DecidableEq X] {x : X} (hx : x ∈ P.solutions) :
    ∃ i j : X, ∃ t : unitInterval, ∃ p : ℝ,
      let d := FinDist.mixture t (FinDist.pure i) (FinDist.pure j)
      0 ≤ d.expect (P.ineq ()) ∧ 0 ≤ p ∧
        ∀ y, P.lagrangian (fun _ ↦ p) Empty.elim y ≤ d.expect P.objective :=
  P.exists_menu_certificate hx

example {x : X} (hx : x ∈ P.solutions) :
    ∃ δ : ℝ, IsGreatest {z | ∃ d : FinDist X, 0 ≤ d.expect (P.ineq ()) ∧
        z = d.expect P.objective - P.objective x} δ ∧
      IsLeast {ε | ∃ p : ℝ, 0 ≤ p ∧ ∀ y,
        P.lagrangian (fun _ ↦ p) Empty.elim y ≤ P.objective x + ε} δ :=
  P.finite_menu_gap hx

example {x : X} (hx : x ∈ P.solutions) :
    (∃ p : ℝ, 0 ≤ p ∧ ∀ y, P.lagrangian (fun _ ↦ p) Empty.elim y ≤ P.objective x) ↔
      ∀ d : FinDist X, 0 ≤ d.expect (P.ineq ()) → d.expect P.objective ≤ P.objective x :=
  P.menu_support_iff hx

end

/- The three runs consume 0, 1 and 3 hours against capacity 1. The best pure profit
is 4. An optimal lottery earns 6. Its existence follows from the two price inequalities
for idle and long runs and the matching upper certificate at price 6. -/
public noncomputable def plant : ConstrainedProgram (Fin 3) Unit Empty where
  objective i := if i = 0 then 0 else if i = 1 then 4 else 18
  ineq _ i := if i = 0 then 1 else if i = 1 then 0 else -2
  eq := Empty.elim

example : IsGreatest {z | ∃ d : FinDist (Fin 3), 0 ≤ d.expect (plant.ineq ()) ∧
    z = d.expect plant.objective - 4} 2 := by
  have hx : (1 : Fin 3) ∈ plant.solutions := by
    rw [ConstrainedProgram.mem_solutions_iff]
    refine ⟨by norm_num [plant, ConstrainedProgram.feasible], ?_⟩
    intro i hi
    have h := hi.1 ()
    fin_cases i <;> norm_num [plant] at h <;> norm_num [plant]
  obtain ⟨δ, hgain, ⟨⟨p, _, hp⟩, hmin⟩⟩ := plant.finite_menu_gap hx
  have upper : δ ≤ 2 := by
    refine hmin ⟨6, by norm_num, fun i ↦ ?_⟩
    fin_cases i <;> norm_num [plant, ConstrainedProgram.lagrangian]
  have idle := hp 0
  have long := hp 2
  norm_num [plant, ConstrainedProgram.lagrangian] at idle long
  have he : δ = 2 := by linarith
  rw [he, show plant.objective 1 = 4 by norm_num [plant]] at hgain
  exact hgain

end MathEconLibTest.Optimization.FiniteMenu
