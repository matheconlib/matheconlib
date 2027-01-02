/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.OrganizationBoundary
import Mathlib.Tactic

/-! # Three-task organization boundary witness -/

@[expose] public section

open MathEconLib.Choice.OrganizationBoundary
open scoped BigOperators

namespace MathEconLibTest.Choice.OrganizationBoundary

/-- Internal governance cost of the three-task example. -/
def g (e : Fin 3 × Fin 3) : ℝ :=
  if e = (0, 2) then 3 else 0

/-- External transaction cost of the three-task example. -/
def t (e : Fin 3 × Fin 3) : ℝ :=
  if e = (0, 1) then 1 else if e = (1, 2) then 2 else 0

/-- Organization grouping the first two tasks. -/
def ab : Setoid (Fin 3) := Setoid.ker fun i : Fin 3 => decide (i = 2)
/-- Organization grouping the last two tasks. -/
def bc : Setoid (Fin 3) := Setoid.ker fun i : Fin 3 => decide (i = 0)

open Classical in
private theorem three_cost (p : Setoid (Fin 3)) :
    cost g t p = (if p.r 0 1 then 0 else 1) + (if p.r 1 2 then 0 else 2) +
      (if p.r 0 2 then 3 else 0) := by
  classical
  norm_num [cost, pairCost, g, t, Fintype.sum_prod_type, Fin.sum_univ_succ,
    Fin.sum_univ_two]
  ring

private theorem ab_cost : cost g t ab = 2 := by
  classical
  rw [three_cost]
  have h01 : ab.r 0 1 := by
    change decide ((0 : Fin 3) = 2) = decide ((1 : Fin 3) = 2)
    decide
  have h12 : ¬ ab.r 1 2 := by
    change decide ((1 : Fin 3) = 2) ≠ decide ((2 : Fin 3) = 2)
    decide
  have h02 : ¬ ab.r 0 2 := by
    change decide ((0 : Fin 3) = 2) ≠ decide ((2 : Fin 3) = 2)
    decide
  norm_num [h01, h12, h02]

private theorem bc_cost : cost g t bc = 1 := by
  classical
  rw [three_cost]
  have h01 : ¬ bc.r 0 1 := by
    change decide ((0 : Fin 3) = 0) ≠ decide ((1 : Fin 3) = 0)
    decide
  have h12 : bc.r 1 2 := by
    change decide ((1 : Fin 3) = 0) = decide ((2 : Fin 3) = 0)
    decide
  have h02 : ¬ bc.r 0 2 := by
    change decide ((0 : Fin 3) = 0) ≠ decide ((2 : Fin 3) = 0)
    decide
  norm_num [h01, h12, h02]

/-- Grouping 0 and 1 is at least as good as every coarsening, not only a sampled merger. -/
theorem ab_no_profitable_coarsening (q : Setoid (Fin 3)) (hq : Coarsens ab q) :
    cost g t ab ≤ cost g t q := by
  classical
  have hab : ab.r 0 1 := by
    change decide ((0 : Fin 3) = 2) = decide ((1 : Fin 3) = 2)
    decide
  have h01 : q.r 0 1 := hq _ _ hab
  have hlink : q.r 0 2 ↔ q.r 1 2 :=
    ⟨fun h => q.iseqv.trans (q.iseqv.symm h01) h,
      fun h => q.iseqv.trans h01 h⟩
  rw [ab_cost, three_cost]
  simp only [h01, ite_true]
  by_cases h : q.r 1 2
  · have h' := hlink.mpr h
    norm_num [h, h']
  · have h' : ¬ q.r 0 2 := fun hc => h (hlink.mp hc)
    norm_num [h, h']

/-- Grouping 0 and 1 is at least as good as every refinement, not only a sampled split. -/
theorem ab_no_profitable_refinement (q : Setoid (Fin 3)) (hq : Coarsens q ab) :
    cost g t ab ≤ cost g t q := by
  classical
  have h02 : ¬ q.r 0 2 := fun h => by
    have haa := hq _ _ h
    change decide ((0 : Fin 3) = 2) = decide ((2 : Fin 3) = 2) at haa
    exact (by decide : (false : Bool) ≠ true) haa
  have h12 : ¬ q.r 1 2 := fun h => by
    have haa := hq _ _ h
    change decide ((1 : Fin 3) = 2) = decide ((2 : Fin 3) = 2) at haa
    exact (by decide : (false : Bool) ≠ true) haa
  rw [ab_cost, three_cost]
  simp only [h02, h12, ite_false]
  by_cases h : q.r 0 1 <;> norm_num [h]

/-- Yet a different organization is strictly cheaper. Coarsening/refinement optimality
does not imply global optimality. -/
theorem ab_strict_reorganization : cost g t bc < cost g t ab := by
  rw [ab_cost, bc_cost]
  norm_num

/-- The alternative is globally optimal, with actual minimum cost one. -/
theorem bc_globally_optimal (q : Setoid (Fin 3)) : cost g t bc ≤ cost g t q := by
  classical
  rw [bc_cost, three_cost]
  by_cases h01 : q.r 0 1
  · by_cases h12 : q.r 1 2
    · have h02 := q.iseqv.trans h01 h12
      norm_num [h01, h12, h02]
    · by_cases h02 : q.r 0 2 <;> norm_num [h01, h12, h02]
  · by_cases h12 : q.r 1 2 <;> by_cases h02 : q.r 0 2 <;> norm_num [h01, h12, h02]

example : (∀ e, 0 ≤ g e) ∧ (∀ e, 0 ≤ t e) := by
  constructor
  · intro e
    unfold g
    split_ifs <;> norm_num
  · intro e
    unfold t
    split_ifs <;> norm_num

end MathEconLibTest.Choice.OrganizationBoundary
