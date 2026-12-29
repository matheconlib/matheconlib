/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-! A unit of output requires both labor and electricity. -/

set_option linter.privateModule false

namespace ResourceAcquisitionTest

open MathEconLib.Optimization FiniteLP SharedInvestment ResourceAcquisition

private def plant : Matrix Bool Unit ℝ := fun _ _ ↦ 1
private def supply : Matrix Bool Bool ℝ := fun r j ↦ if r = j then 1 else 0
private def revenue : Unit → ℝ := fun _ ↦ 3
private noncomputable def curve : Bool → ℝ := fun _ ↦ 1 / 4

-- Either input alone is worthless. The two individual price witnesses disagree.
example :
    (∀ j ∈ (Finset.univ : Finset Bool), ¬ Gain plant 0 revenue 0 0 supply 1 curve {j}) ∧
      Gain plant 0 revenue 0 0 supply 1 curve Finset.univ := by
  apply (complementarity_iff (by norm_num [Feasible, Matrix.mulVec, dotProduct])
    (by simp) (by simp) (by intro j; norm_num [curve])).mpr
  constructor
  · intro j _
    refine ⟨fun r ↦ if r = j then 0 else 3, ?_⟩
    cases j <;> norm_num [Priced, Feasible, Covers, plant, supply, revenue, marginal,
      Matrix.mulVec, dotProduct, Fintype.sum_bool, Bool.forall_bool]
  · intro p hp
    have hl := hp.2.1.2 ()
    norm_num [plant, revenue, marginal, Matrix.mulVec, dotProduct, Fintype.sum_bool] at hl
    by_cases ht : 1 < p true
    · exact ⟨true, Finset.mem_univ _, by
        simpa [supply, Matrix.mulVec, dotProduct, Fintype.sum_bool] using ht⟩
    · refine ⟨false, Finset.mem_univ _, ?_⟩
      norm_num [supply, Matrix.mulVec, dotProduct, Fintype.sum_bool]
      linarith

-- Buying one unit of each at clearing prices 3/2 yields optimal welfare 1/2.
example :
    Optimal (rows plant supply Finset.univ) 0 (Sum.elim revenue (-1))
      (Sum.elim 0 curve) 1 ∧
    welfare (Sum.elim revenue (-1 : Bool → ℝ)) (Sum.elim 0 curve) 1 = 1 / 2 := by
  constructor
  · apply (optimal_iff ?_).mpr
    · refine ⟨fun _ ↦ 3 / 2, ?_⟩
      norm_num [Priced, Feasible, Covers, rows, plant, supply, revenue, curve, marginal,
        Matrix.mulVec, dotProduct, Fintype.sum_bool, Bool.forall_bool, Fintype.sum_sum_type,
        Sum.forall]
    · rintro (_ | _) <;> norm_num [curve]
  · norm_num [welfare, revenue, curve, Fintype.sum_sum_type, Fintype.sum_bool]

end ResourceAcquisitionTest
