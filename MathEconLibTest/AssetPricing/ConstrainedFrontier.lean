/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLibExamples.AssetPricing.ConstrainedFrontier

/-! # Variance minimization with different feasible means -/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLibExamples.PortfolioAllocation
open MathEconLibExamples.ConstrainedFrontier

/-- Both zero and the unit payoff are feasible. Their means differ, yet the zero payoff
minimizes variance, and the residual variance bound for the unit payoff is attained. -/
example {Ω : Type*} [Fintype Ω] (π : FinDist Ω) :
    mean π 0 ≠ mean π (fun _ ↦ 1) ∧
    (∀ y ∈ (Set.univ : Set (Ω → ℝ)), cov π 0 0 ≤ cov π y y) ∧
    cov π (fun _ ↦ 1) (fun _ ↦ 1) - cov π 0 0 =
      cov π ((fun _ ↦ 1) - 0) ((fun _ ↦ 1) - 0) := by
  have h := (minimum_iff π convex_univ (Set.mem_univ 0)).mpr fun y _ ↦ by
    rw [cov_comm π 0, map_zero]
  refine ⟨?_, h, ?_⟩
  · rw [map_zero, show mean π (fun _ ↦ 1) = 1 from π.expect_const 1]
    exact zero_ne_one
  · exact (sharp_bound π convex_univ (Set.mem_univ 0) (Set.mem_univ (fun _ ↦ 1)) h).2.mpr
      (by rw [cov_comm π 0, map_zero])
