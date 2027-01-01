/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.FertilizerAllocation
import Mathlib.Tactic

/-!
# Synthetic two-field benefit and price certificate controls

The fixtures check a divisible allocation with heterogeneous saturating benefits.
They are not agronomic calibration.
-/

@[expose] public noncomputable section
namespace MathEconLibTest.FertilizerAllocation

open MathEconLib MathEconLib.Preferences
open MathEconLibExamples.FertilizerAllocation

-- Synthetic two-field benefit potentials, not agronomic calibration.
private noncomputable def p : Fin 2 → ℝ := fun i => if i = 0 then 4 else 16
private def k : Fin 2 → ℝ := fun _ => 1
private def c : Fin 2 → ℝ := fun _ => 1
private def u : Fin 2 → ℝ := fun _ => 4
private def x : Fin 2 → ℝ := fun i => if i = 0 then 1 else 3
private def equalSplit : Fin 2 → ℝ := fun _ => 2

private theorem hfeasible : Feasible c u 4 x := by
  constructor
  · intro i
    fin_cases i <;> norm_num [x, u]
  · norm_num [spend, c, x, Fin.sum_univ_two]

private theorem hprice : Priced p k c u 4 x 1 := by
  refine priced_of_margins p k c u 4 x 1 hfeasible (by norm_num) ?_ ?_ ?_
  · norm_num [spend, c, x, Fin.sum_univ_two]
  · intro i _
    fin_cases i <;> norm_num [marginal, p, k, c, x]
  · intro i _
    fin_cases i <;> norm_num [marginal, p, k, c, x]

example : x ∈ Choice.maximizers (Preference.ofUtility (value p k))
    {z | Feasible c u 4 z} :=
  certified_maximizer p k c u 4 x 1
    (by intro i; fin_cases i <;> norm_num [p])
    (by intro i; norm_num [k]) hfeasible hprice

example (y : Fin 2 → ℝ) (hy : Feasible c u 4 y) (he : value p k x ≤ value p k y) :
    x = y :=
  certified_unique p k c u 4 x y 1 (by intro i; fin_cases i <;> norm_num [p])
    (by intro i; norm_num [k]) hfeasible hy hprice he

-- Equal splitting satisfies the same budget but loses exactly two thirds.
example : Feasible c u 4 equalSplit := by
  constructor
  · intro i
    norm_num [equalSplit, u]
  · norm_num [spend, c, equalSplit, Fin.sum_univ_two]

example : value p k x - value p k equalSplit = 2 / 3 := by
  norm_num [value, benefit, p, k, x, equalSplit, Fin.sum_univ_two]

-- Without positive potentials, strict uniqueness fails even between different inputs.
example : benefit 0 1 0 = benefit 0 1 1 := by norm_num [benefit]

-- At a cap only the downward direction is admissible: positive margin can be optimal.
theorem upper_cap_control : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (2 : ℝ) * (t - 1) ≤ 0 :=
  (local_margin_iff (m := 2) (x := 1) (u := 1) (by norm_num) le_rfl).mpr
    ⟨fun _ => by norm_num, fun h => (lt_irrefl _ h).elim⟩

#print axioms MathEconLibExamples.FertilizerAllocation.benefit
#print axioms MathEconLibExamples.FertilizerAllocation.marginal
#print axioms MathEconLibExamples.FertilizerAllocation.curvature
#print axioms MathEconLibExamples.FertilizerAllocation.benefit_gap
#print axioms MathEconLibExamples.FertilizerAllocation.curvature_nonneg
#print axioms MathEconLibExamples.FertilizerAllocation.curvature_pos
#print axioms MathEconLibExamples.FertilizerAllocation.value
#print axioms MathEconLibExamples.FertilizerAllocation.spend
#print axioms MathEconLibExamples.FertilizerAllocation.Feasible
#print axioms MathEconLibExamples.FertilizerAllocation.Priced
#print axioms MathEconLibExamples.FertilizerAllocation.local_margin_iff
#print axioms MathEconLibExamples.FertilizerAllocation.priced_of_margins
#print axioms MathEconLibExamples.FertilizerAllocation.price_gap
#print axioms MathEconLibExamples.FertilizerAllocation.regret_lower
#print axioms MathEconLibExamples.FertilizerAllocation.certified_maximizer
#print axioms MathEconLibExamples.FertilizerAllocation.certified_unique

end MathEconLibTest.FertilizerAllocation
