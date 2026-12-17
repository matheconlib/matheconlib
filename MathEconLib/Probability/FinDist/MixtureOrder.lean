/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

public import MathEconLib.Probability.FinDist.IncreasingConcave
import MathEconLib.Probability.FinDist.Convex

/-!
# Increasing concave order of finite mixtures

* `FinDist.increasingConcaveLE_finMixture` compares mixtures with the same weights by comparing
  their positive-weight components.
* `FinDist.increasingConcaveLE_finMixture_expect` applies Jensen's inequality in each component.
  The mixture and the lottery of component means have the same expected payoff by
  `FinDist.expect_finMixture`.
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Mixing two families with the same weights preserves increasing concave order if each
positive-weight pair is ordered. The two families may have different atom types. -/
theorem increasingConcaveLE_finMixture {ι : Type*} [Fintype ι] (weights : FinDist ι)
    (left : ι → FinDist α) (x : α → ℝ) (right : ι → FinDist β) (y : β → ℝ)
    (h : ∀ i, 0 < weights.pmf i → IncreasingConcaveLE (left i) x (right i) y) :
    IncreasingConcaveLE (weights.finMixture left) x (weights.finMixture right) y := by
  intro t
  rw [expect_finMixture, expect_finMixture, expect_eq_sum_support, expect_eq_sum_support]
  exact Finset.sum_le_sum fun i hi ↦
    smul_le_smul_of_nonneg_left (h i (Finset.mem_filter.mp hi).2 t) (weights.nonneg i)

/-- Replacing each component of a finite mixture by its expected payoff raises the lottery
in increasing concave order. The component means are distributed according to `weights`. -/
theorem increasingConcaveLE_finMixture_expect (weights : FinDist β) (components : β → FinDist α)
    (x : α → ℝ) :
    IncreasingConcaveLE (weights.finMixture components) x weights (fun b ↦ (components b).expect x) := by
  apply increasingConcaveLE_iff_expect_le.mpr
  intro u _ hu
  rw [expect_finMixture]
  exact weights.expect_mono _ _ fun b ↦
    (components b).expect_comp_le_of_concaveOn hu (fun _ _ ↦ Set.mem_univ _)

end MathEconLib.Probability.FinDist
