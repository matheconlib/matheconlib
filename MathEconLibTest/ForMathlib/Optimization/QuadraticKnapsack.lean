/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Continuous quadratic knapsack: API pins

This client imports only the public `MathEconLib` umbrella. The pins fix the agreed statements from
#842: the feasibility criterion, optimality as `IsMinOn` over the feasible set, the exact cost-gap
identity, clipped optimality, the characterization without target bounds, uniqueness, and the
endpoint targets. Labels range over any finite type, including an empty one.

The liquidation application lives in `MathEconLibExamples/Optimization/Liquidation.lean`.
-/

open QuadraticKnapsack

universe u

namespace MathEconLibTest.Optimization.QuadraticKnapsack

/-! ## Definitions -/

example : ∀ {ι : Type u} (η c : ι → ℝ) (μ : ℝ) (k : ι),
    clipped η c μ k = min (c k) (μ / η k) :=
  @clipped_apply

example : ∀ {ι : Type u} [Fintype ι] (η v : ι → ℝ), cost η v = ∑ k, η k * v k ^ 2 :=
  fun _ _ ↦ rfl

example : ∀ {ι : Type u} [Fintype ι] (c : ι → ℝ) (X : ℝ) (v : ι → ℝ),
    IsFeasible c X v ↔ (∀ k, 0 ≤ v k) ∧ (∀ k, v k ≤ c k) ∧ ∑ k, v k = X :=
  fun _ _ _ ↦ Iff.rfl

example : ∀ {ι : Type u} [Fintype ι] (η c : ι → ℝ) (X : ℝ) (v : ι → ℝ),
    IsOptimal η c X v ↔ IsFeasible c X v ∧ IsMinOn (cost η) {w | IsFeasible c X w} v :=
  fun _ _ _ _ ↦ Iff.rfl

/-! ## Feasibility -/

example : ∀ {ι : Type u} [Fintype ι] {c : ι → ℝ} {X : ℝ},
    (∃ v, IsFeasible c X v) ↔ (∀ k, 0 ≤ c k) ∧ 0 ≤ X ∧ X ≤ ∑ k, c k :=
  @exists_isFeasible_iff

/-! ## Cost-gap certificate -/

example : ∀ {ι : Type u} [Fintype ι] (η v w : ι → ℝ) (μ : ℝ), ∑ k, w k = ∑ k, v k →
    cost η w - cost η v =
      ∑ k, η k * (w k - v k) ^ 2 + 2 * ∑ k, (μ - η k * v k) * (v k - w k) :=
  @cost_sub_cost_eq

example : ∀ {ι : Type u} [Fintype ι] {η c w : ι → ℝ} {μ : ℝ}, (∀ k, 0 < η k) →
    (∀ k, w k ≤ c k) → ∑ k, w k = ∑ k, clipped η c μ k →
    ∑ k, η k * (w k - clipped η c μ k) ^ 2 ≤ cost η w - cost η (clipped η c μ) :=
  @sum_sq_le_cost_sub

/-! ## Clipped optimality, characterization and uniqueness -/

example : ∀ {ι : Type u} [Fintype ι] {η c : ι → ℝ} {μ X : ℝ}, (∀ k, 0 < η k) →
    (∀ k, 0 ≤ c k) → 0 ≤ μ → ∑ k, clipped η c μ k = X → IsOptimal η c X (clipped η c μ) :=
  @isOptimal_clipped

example : ∀ {ι : Type u} [Fintype ι] {η c v : ι → ℝ} {X : ℝ}, (∀ k, 0 < η k) →
    (∀ k, 0 ≤ c k) →
    (IsOptimal η c X v ↔ ∃ μ, 0 ≤ μ ∧ ∑ k, clipped η c μ k = X ∧ v = clipped η c μ) :=
  @isOptimal_iff

example : ∀ {ι : Type u} [Fintype ι] {η c : ι → ℝ} {X : ℝ}, (∀ k, 0 < η k) →
    (∀ k, 0 ≤ c k) → 0 ≤ X → X ≤ ∑ k, c k → ∃! v, IsOptimal η c X v :=
  @existsUnique_isOptimal

/-! ## Endpoint targets -/

example : ∀ {ι : Type u} {η c : ι → ℝ} {μ : ℝ}, (∀ k, 0 < η k) →
    (clipped η c μ = c ↔ ∀ k, η k * c k ≤ μ) :=
  @clipped_eq_cap_iff

example : ∀ {ι : Type u} [Fintype ι] {η c : ι → ℝ}, (∀ k, 0 < η k) → (∀ k, 0 ≤ c k) →
    IsOptimal η c 0 0 :=
  @isOptimal_zero

example : ∀ {ι : Type u} [Fintype ι] {η c : ι → ℝ}, (∀ k, 0 ≤ c k) →
    IsOptimal η c (∑ k, c k) c :=
  @isOptimal_cap

/-! ## Marginal conditions and applications -/

example : ∀ {ι : Type u} [Fintype ι] {η c v : ι → ℝ} {X : ℝ}, (∀ k, 0 < η k) →
    IsOptimal η c X v → ∀ {i j : ι}, v i < c i → v j < c j → η i * v i = η j * v j :=
  @IsOptimal.mul_eq_mul_of_lt_cap

example : ∀ {ι : Type u} [Fintype ι] {η c : ι → ℝ} {X u : ℝ}, (∀ k, 0 < η k) → 0 < u →
    ∀ {i j : ι}, u < c i → u < c j → η i ≠ η j → ¬ IsOptimal η c X (fun _ ↦ u) :=
  @not_isOptimal_const

example : ∀ {ι : Type u} [Fintype ι] {V : ι → ℝ} {a ρ X : ℝ}, (∀ k, 0 < V k) → 0 < a →
    0 ≤ ρ → 0 ≤ X → X ≤ ρ * ∑ k, V k →
    IsOptimal (fun k ↦ a / V k) (fun k ↦ ρ * V k) X (fun k ↦ X / (∑ j, V j) * V k) :=
  @isOptimal_proportional

/-! ## Empty label type -/

example : ∃! v, IsOptimal (fun _ : Empty ↦ (1 : ℝ)) (fun _ ↦ 0) 0 v :=
  existsUnique_isOptimal (fun _ ↦ one_pos) (fun _ ↦ le_rfl) le_rfl (by simp)

example : IsOptimal (fun _ : Empty ↦ (1 : ℝ)) (fun _ ↦ 0) 0 0 :=
  isOptimal_zero (fun _ ↦ one_pos) (fun _ ↦ le_rfl)

/-! ## Least nonnegative multiplier -/

example : ∀ {ι : Type u} [Fintype ι] {η : ι → ℝ}, (∀ k, 0 < η k) → ∀ (c : ι → ℝ) (μ : ℝ),
    MathEconLib.WeightedShortfall.loss (fun k ↦ (η k)⁻¹) (fun k ↦ η k * c k) μ =
      (∑ k, c k) - ∑ k, clipped η c μ k :=
  @loss_eq_sum_sub_sum_clipped

example : ∀ {ι : Type u} [Fintype ι] {η c : ι → ℝ} {X : ℝ}, (∀ k, 0 < η k) →
    (∀ k, 0 ≤ c k) → 0 ≤ X → X ≤ ∑ k, c k →
    IsLeast {μ : ℝ | 0 ≤ μ ∧ ∑ k, clipped η c μ k = X} (leastMultiplier η c X) :=
  @isLeast_multiplier

example : ∀ {ι : Type u} [Fintype ι] {η c : ι → ℝ} {X : ℝ}, (∀ k, 0 < η k) →
    (∀ k, 0 ≤ c k) → 0 ≤ X → X ≤ ∑ k, c k → ∃ μ, 0 ≤ μ ∧ ∑ k, clipped η c μ k = X :=
  @exists_multiplier

example (η c : Empty → ℝ) : leastMultiplier η c 0 = 0 := by
  simp [leastMultiplier, MathEconLib.WeightedShortfall.bound, MathEconLib.WeightedShortfall.active]

-- Both weighted caps are six. Every larger level fills both caps too.
example : leastMultiplier (fun i : Bool ↦ if i then 2 else 3)
    (fun i ↦ if i then 3 else 2) 5 = 6 := by
  norm_num [leastMultiplier, MathEconLib.WeightedShortfall.bound,
    MathEconLib.WeightedShortfall.active, MathEconLib.WeightedShortfall.loss, Fintype.sum_bool,
    Finset.sum_filter]

end MathEconLibTest.Optimization.QuadraticKnapsack
