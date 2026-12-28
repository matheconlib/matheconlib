/-
Copyright (c) 2026 Alexis Akira Toda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexis Akira Toda
-/
module

import MathEconLib

/-!
# API pins for constrained programs (MM1)

The optimization layer is young, so its public API is pinned here rather than in
`ApiStability.lean`; the pins move there once an in-library caller lands (MM2, #881). This file
is a `module` that imports only `MathEconLib`, so a missing public export fails the build. Each
`example` restates a public declaration with its full type. Design: #878.
-/

open MathEconLib.Optimization MathEconLib.Choice MathEconLib.Preferences

universe u v w

namespace MathEconLibTest.Optimization.Compatibility

-- Global solutions are the shared feasible maximizers of the objective.
example : ∀ {X : Type u} {I : Type v} {J : Type w} (P : ConstrainedProgram X I J),
    P.solutions = maximizers (Preference.ofUtility P.objective) P.feasible :=
  fun _ ↦ rfl

-- Feasibility is nonnegative inequality constraints and vanishing equality constraints.
example : ∀ {X : Type u} {I : Type v} {J : Type w} (P : ConstrainedProgram X I J),
    P.feasible = {x | (∀ i, 0 ≤ P.ineq i x) ∧ ∀ j, P.eq j x = 0} :=
  fun _ ↦ rfl

/-- Solutions are feasible `IsMaxOn` points. -/
example : ∀ {X : Type u} {I : Type v} {J : Type w} (P : ConstrainedProgram X I J) {x : X},
    x ∈ P.solutions ↔ x ∈ P.feasible ∧ IsMaxOn P.objective P.feasible x :=
  @ConstrainedProgram.mem_solutions_iff

-- Local solutions use the feasible-set neighbourhood filter.
example : ∀ {X : Type u} {I : Type v} {J : Type w} (P : ConstrainedProgram X I J)
    [TopologicalSpace X] (x : X),
    P.IsLocalSolution x ↔ x ∈ P.feasible ∧ IsLocalMaxOn P.objective P.feasible x :=
  fun _ _ _ ↦ Iff.rfl

-- The Lagrangian adds multiplier-weighted constraint values to the objective.
example : ∀ {X : Type u} {I : Type v} {J : Type w} (P : ConstrainedProgram X I J)
    [Fintype I] [Fintype J] (lam : I → ℝ) (mu : J → ℝ) (x : X),
    P.lagrangian lam mu x =
      P.objective x + ∑ i, lam i * P.ineq i x + ∑ j, mu j * P.eq j x :=
  fun _ _ _ _ _ _ ↦ rfl

/-- Solutions are invariant under strictly increasing transformations of the objective. -/
example : ∀ {X : Type u} {I : Type v} {J : Type w} (P : ConstrainedProgram X I J)
    {φ : ℝ → ℝ}, StrictMono φ → (P.mapObjective φ).solutions = P.solutions :=
  @ConstrainedProgram.solutions_mapObjective

/-- Lagrangian sufficiency needs no differentiability or convexity. -/
example : ∀ {X : Type u} {I : Type v} {J : Type w} (P : ConstrainedProgram X I J)
    [Fintype I] [Fintype J] {lam : I → ℝ} {mu : J → ℝ} {x : X},
    x ∈ P.feasible → (∀ i, 0 ≤ lam i) → (∀ i, lam i * P.ineq i x = 0) →
      IsMaxOn (P.lagrangian lam mu) P.feasible x → x ∈ P.solutions :=
  @ConstrainedProgram.mem_solutions_of_isMaxOn_lagrangian

-- KKT points: feasibility, a stationary Lagrangian, nonnegative inequality multipliers, and
-- complementary slackness.
example : ∀ {X : Type u} {I : Type v} {J : Type w} (P : ConstrainedProgram X I J)
    [Fintype I] [Fintype J] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (lam : I → ℝ) (mu : J → ℝ) (x : X),
    P.IsKKTPoint lam mu x ↔
      x ∈ P.feasible ∧ HasFDerivAt (P.lagrangian lam mu) (0 : StrongDual ℝ X) x ∧
        (∀ i, 0 ≤ lam i) ∧ ∀ i, lam i * P.ineq i x = 0 :=
  fun _ _ _ _ _ _ _ _ ↦
    ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Minimization maximizes the negated objective over the same feasible set. -/
example : ∀ {X : Type u} {I : Type v} {J : Type w} (P : ConstrainedProgram X I J) {x : X},
    x ∈ (P.mapObjective Neg.neg).solutions ↔
      x ∈ P.feasible ∧ IsMinOn P.objective P.feasible x :=
  @ConstrainedProgram.mem_solutions_neg_iff

/-- Local solutions are invariant under strictly increasing transformations of the objective. -/
example : ∀ {X : Type u} {I : Type v} {J : Type w} (P : ConstrainedProgram X I J)
    [TopologicalSpace X] {φ : ℝ → ℝ}, StrictMono φ → ∀ {x : X},
    (P.mapObjective φ).IsLocalSolution x ↔ P.IsLocalSolution x :=
  @ConstrainedProgram.isLocalSolution_mapObjective_iff

/-- Multipliers scale by the slope `d > 0` of the transformation at a differentiable KKT point. -/
example : ∀ {X : Type u} {I : Type v} {J : Type w} (P : ConstrainedProgram X I J)
    [Fintype I] [Fintype J] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {lam : I → ℝ} {mu : J → ℝ} {x : X} {f' : StrongDual ℝ X} {φ : ℝ → ℝ} {d : ℝ},
    P.IsKKTPoint lam mu x → HasFDerivAt P.objective f' x →
      HasDerivAt φ d (P.objective x) → 0 < d →
      (P.mapObjective φ).IsKKTPoint (d • lam) (d • mu) x :=
  @ConstrainedProgram.IsKKTPoint.mapObjective

end MathEconLibTest.Optimization.Compatibility
