/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib

/-!
# Quadratic knapsack constrained-program API pins
-/

universe u

namespace MathEconLibTest.Optimization.QuadraticKnapsackBridge

open _root_.QuadraticKnapsack MathEconLib.Optimization.QuadraticKnapsack

example : ∀ {ι : Type u} [Fintype ι] {η c v : ι → ℝ} {X : ℝ},
    v ∈ (toConstrainedProgram η c X).feasible ↔ IsFeasible c X v :=
  @mem_feasible_toConstrainedProgram_iff

example : ∀ {ι : Type u} [Fintype ι] {η c v : ι → ℝ} {X : ℝ},
    IsOptimal η c X v ↔ v ∈ (toConstrainedProgram η c X).solutions :=
  @isOptimal_iff_mem_solutions

example : ∀ {ι : Type u} [Fintype ι] {η c : ι → ℝ} {μ X : ℝ}, (∀ k, 0 < η k) →
    (∀ k, 0 ≤ c k) → 0 ≤ μ → ∑ k, clipped η c μ k = X →
    clipped η c μ ∈ (toConstrainedProgram η c X).solutions :=
  @clipped_mem_solutions

end MathEconLibTest.Optimization.QuadraticKnapsackBridge
