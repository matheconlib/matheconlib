/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

public import MathEconLib.Probability.FinDist.IncreasingConcave
import MathEconLib.Probability.FinDist.Convex

/-!
# Increasing concave order of finite mixtures and their component means

`FinDist.increasingConcaveLE_finMixture_expect` applies Jensen's inequality in each component.
The mixture and the lottery of component means have the same expected payoff by
`FinDist.expect_finMixture`.
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist

variable {α β : Type*} [Fintype α] [Fintype β]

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
