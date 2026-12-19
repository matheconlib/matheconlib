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

/-! ## Optimization — KKT with linear constraints (MM2, #869) -/

/-- Farkas' lemma for finitely many linear functionals, with equality constraints. -/
example : ∀ {V : Type u} {ι : Type v} {κ : Type w} [AddCommGroup V] [Module ℝ V] [Fintype κ]
    (s : Finset ι) (a : ι → Module.Dual ℝ V) (e : κ → Module.Dual ℝ V) (f : Module.Dual ℝ V),
    (∀ v, (∀ i ∈ s, 0 ≤ a i v) → (∀ j, e j v = 0) → 0 ≤ f v) →
      ∃ c : ι → ℝ, ∃ d : κ → ℝ, (∀ i, 0 ≤ c i) ∧ f = ∑ i ∈ s, c i • a i + ∑ j, d j • e j :=
  @Module.Dual.exists_nonneg_sum_add_sum_eq_of_forall_nonneg

-- Affine constraints: every constraint is a continuous linear functional plus a constant.
example : ∀ {X : Type u} {I : Type v} {J : Type w} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : ConstrainedProgram X I J),
    P.HasAffineConstraints ↔
      (∀ i, ∃ (a : StrongDual ℝ X) (b : ℝ), ∀ x, P.ineq i x = a x + b) ∧
        ∀ j, ∃ (a : StrongDual ℝ X) (b : ℝ), ∀ x, P.eq j x = a x + b :=
  fun _ ↦ Iff.rfl

/-- KKT necessity with affine constraints, at every local solution with a derivative. -/
example : ∀ {X : Type u} {I : Type v} {J : Type w} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : ConstrainedProgram X I J} [Fintype I] [Fintype J], P.HasAffineConstraints →
      ∀ {x : X}, P.IsLocalSolution x → ∀ {f' : StrongDual ℝ X}, HasFDerivAt P.objective f' x →
        ∃ lam mu, P.IsKKTPoint lam mu x :=
  @ConstrainedProgram.IsLocalSolution.exists_isKKTPoint_of_affine

-- Reduced KKT conditions with nonnegativity multipliers eliminated: equivalent to full KKT for
-- `P.withNonneg`.
example : ∀ {N : Type u} {I : Type v} {J : Type w} (P : ConstrainedProgram (N → ℝ) I J)
    [Fintype N] [Fintype I] [Fintype J] [DecidableEq N] {lam : I → ℝ} {mu : J → ℝ}
    {x : N → ℝ},
    (∃ nu, P.withNonneg.IsKKTPoint (Sum.elim lam nu) mu x) ↔ P.IsKKTPointNonneg lam mu x :=
  @ConstrainedProgram.exists_isKKTPoint_withNonneg_iff

/-- KKT necessity with affine constraints and nonnegativity constraints dropped. -/
example : ∀ {N : Type u} {I : Type v} {J : Type w} [Fintype N] [Fintype I] [Fintype J]
    [DecidableEq N] {P : ConstrainedProgram (N → ℝ) I J}, P.HasAffineConstraints →
      ∀ {x : N → ℝ}, P.withNonneg.IsLocalSolution x →
        ∀ {f' : StrongDual ℝ (N → ℝ)}, HasFDerivAt P.objective f' x →
          ∃ lam mu, P.IsKKTPointNonneg lam mu x :=
  @ConstrainedProgram.IsLocalSolution.isKKTPointNonneg_of_affine

end MathEconLibTest.Optimization.Compatibility
