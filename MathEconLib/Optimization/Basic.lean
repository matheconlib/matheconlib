/-
Copyright (c) 2026 Alexis Akira Toda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexis Akira Toda
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Constrained programs

A constrained program maximizes a real objective subject to
inequality constraints `0 ≤ g i x` and equality constraints `h j x = 0`; the Lagrangian
requires finitely many of each. Global solutions are
defined as the shared feasible maximizers `Choice.maximizers`, so every choice-theoretic result
applies to them. Local solutions need only a topology on the carrier. The Lagrangian and the
KKT predicate fix the interface that the KKT theorems prove.

Constraint shape (affine, convex, quasiconvex, qualified) is a hypothesis of the theorems that
need it, not part of the structure. Minimization is maximization of the negated objective; see
`ConstrainedProgram.mem_solutions_neg_iff`.

Solutions are ordinal: they do not change under a strictly increasing transformation of the
objective. KKT multipliers are not. If the objective is Fréchet differentiable at a KKT point and
the transformation has derivative `d > 0` at the objective value, multiplying both multiplier
families by `d` gives a KKT certificate for the transformed program.

## Main definitions

* `ConstrainedProgram`: objective, inequality constraints and equality constraints.
* `ConstrainedProgram.feasible`, `ConstrainedProgram.solutions`,
  `ConstrainedProgram.IsLocalSolution`, `ConstrainedProgram.active`.
* `ConstrainedProgram.lagrangian`: `f + ∑ λᵢ gᵢ + ∑ μⱼ hⱼ`.
* `ConstrainedProgram.IsKKTPoint`: feasibility, stationarity of the Lagrangian, nonnegative
  inequality multipliers and complementary slackness.

## Main statements

* `ConstrainedProgram.mem_solutions_iff`: solutions are feasible `IsMaxOn` points.
* `ConstrainedProgram.solutions_mapObjective`: solutions are invariant under strictly increasing
  transformations of the objective.
* `ConstrainedProgram.hasFDerivAt_lagrangian`: the derivative of the Lagrangian from the
  derivatives of the objective and the constraints.
* `ConstrainedProgram.mem_solutions_of_isMaxOn_lagrangian`: a feasible maximizer of the Lagrangian
  with nonnegative multipliers and complementary slackness solves the program.
* `ConstrainedProgram.IsKKTPoint.mapObjective`: if the objective is Fréchet differentiable at a
  KKT point and the transformation has derivative `d > 0` at the objective value, the
  multipliers scaled by `d` certify the transformed program.

## References

* Alexis Akira Toda (2025), *Essential Mathematics for Economics*, CRC Press,
  [DOI: 10.1201/9781032698953](https://doi.org/10.1201/9781032698953), Chapters 4 and 12
  (sign convention for maximization, §4.5; local solutions, Thm 12.2; Lagrangian, Thm 12.4).
* Design issue: [MathEconLib #878](https://github.com/matheconlib/matheconlib/issues/878),
  roadmap item MM1 of [#869](https://github.com/matheconlib/matheconlib/issues/869).
-/

@[expose] public section

namespace MathEconLib.Optimization

open Preferences

/-- A maximization program: an objective, inequality constraints `0 ≤ ineq i x`, and
equality constraints `eq j x = 0`. -/
structure ConstrainedProgram (X I J : Type*) where
  /-- The function to maximize. -/
  objective : X → ℝ
  /-- Inequality constraint functions, required to be nonnegative. -/
  ineq : I → X → ℝ
  /-- Equality constraint functions, required to vanish. -/
  eq : J → X → ℝ

namespace ConstrainedProgram

variable {X I J : Type*} (P : ConstrainedProgram X I J)

/-- Points satisfying every explicit constraint. -/
def feasible : Set X := {x | (∀ i, 0 ≤ P.ineq i x) ∧ ∀ j, P.eq j x = 0}

/-- Global solutions are the shared feasible maximizers of the objective. -/
def solutions : Set X := Choice.maximizers (Preference.ofUtility P.objective) P.feasible

theorem mem_solutions_iff {x : X} :
    x ∈ P.solutions ↔ x ∈ P.feasible ∧ IsMaxOn P.objective P.feasible x :=
  Choice.mem_maximizers_ofUtility P.objective

/-- A feasible point maximizing the objective on the feasible set near itself. -/
def IsLocalSolution [TopologicalSpace X] (x : X) : Prop :=
  x ∈ P.feasible ∧ IsLocalMaxOn P.objective P.feasible x

theorem isLocalSolution_of_mem_solutions [TopologicalSpace X] {x : X}
    (hx : x ∈ P.solutions) : P.IsLocalSolution x :=
  ⟨hx.1, ((P.mem_solutions_iff).1 hx).2.isLocalMaxOn⟩

/-- Binding inequality constraints. -/
def active (x : X) : Set I := {i | P.ineq i x = 0}

/-- Replace the objective by a transformation of it, keeping the constraints. -/
def mapObjective (φ : ℝ → ℝ) : ConstrainedProgram X I J :=
  { P with objective := φ ∘ P.objective }

@[simp] theorem mapObjective_objective (φ : ℝ → ℝ) :
    (P.mapObjective φ).objective = φ ∘ P.objective := rfl

@[simp] theorem mapObjective_ineq (φ : ℝ → ℝ) : (P.mapObjective φ).ineq = P.ineq := rfl

@[simp] theorem mapObjective_eq (φ : ℝ → ℝ) : (P.mapObjective φ).eq = P.eq := rfl

@[simp] theorem feasible_mapObjective (φ : ℝ → ℝ) : (P.mapObjective φ).feasible = P.feasible :=
  rfl

/-- Solutions are ordinal: a strictly increasing transformation does not change them. -/
theorem solutions_mapObjective {φ : ℝ → ℝ} (hφ : StrictMono φ) :
    (P.mapObjective φ).solutions = P.solutions := by
  ext x
  simp only [mem_solutions_iff, feasible_mapObjective, isMaxOn_iff,
    mapObjective_objective, Function.comp_apply, hφ.le_iff_le]

/-- Minimization as maximization of the negated objective: the solutions of `P.mapObjective Neg.neg`
are the feasible minimizers of `P.objective`. -/
theorem mem_solutions_neg_iff {x : X} :
    x ∈ (P.mapObjective Neg.neg).solutions ↔ x ∈ P.feasible ∧ IsMinOn P.objective P.feasible x := by
  simp only [mem_solutions_iff, feasible_mapObjective, isMaxOn_iff, isMinOn_iff,
    mapObjective_objective, Function.comp_apply, neg_le_neg_iff]

/-- Local solutions are also invariant under strictly increasing transformations. -/
theorem isLocalSolution_mapObjective_iff [TopologicalSpace X] {φ : ℝ → ℝ} (hφ : StrictMono φ)
    {x : X} : (P.mapObjective φ).IsLocalSolution x ↔ P.IsLocalSolution x := by
  unfold IsLocalSolution
  rw [feasible_mapObjective]
  refine and_congr_right fun _ ↦ ?_
  simp only [IsLocalMaxOn, IsMaxFilter, mapObjective, Function.comp_apply, hφ.le_iff_le]

section Lagrangian

variable [Fintype I] [Fintype J]

/-- The Lagrangian `f + ∑ λᵢ gᵢ + ∑ μⱼ hⱼ` of the maximization program. -/
def lagrangian (lam : I → ℝ) (mu : J → ℝ) (x : X) : ℝ :=
  P.objective x + ∑ i, lam i * P.ineq i x + ∑ j, mu j * P.eq j x

theorem objective_le_lagrangian {lam : I → ℝ} (mu : J → ℝ) (hlam : ∀ i, 0 ≤ lam i) {x : X}
    (hx : x ∈ P.feasible) : P.objective x ≤ P.lagrangian lam mu x := by
  have h1 : 0 ≤ ∑ i, lam i * P.ineq i x :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam i) (hx.1 i)
  have h2 : ∑ j, mu j * P.eq j x = 0 := Finset.sum_eq_zero fun j _ ↦ by simp [hx.2 j]
  simpa only [lagrangian, h2, add_zero] using le_add_of_nonneg_right h1

theorem lagrangian_eq_objective {lam : I → ℝ} (mu : J → ℝ) {x : X}
    (hcs : ∀ i, lam i * P.ineq i x = 0) (hx : x ∈ P.feasible) :
    P.lagrangian lam mu x = P.objective x := by
  simp [lagrangian, hcs, hx.2]

/-- Sufficiency without differentiability: a feasible point that maximizes the Lagrangian over the
feasible set, with nonnegative multipliers and complementary slackness, is a global solution. -/
theorem mem_solutions_of_isMaxOn_lagrangian {lam : I → ℝ} {mu : J → ℝ} {x : X}
    (hx : x ∈ P.feasible) (hlam : ∀ i, 0 ≤ lam i) (hcs : ∀ i, lam i * P.ineq i x = 0)
    (hmax : IsMaxOn (P.lagrangian lam mu) P.feasible x) : x ∈ P.solutions := by
  refine (P.mem_solutions_iff).2 ⟨hx, fun y hy ↦ ?_⟩
  calc P.objective y ≤ P.lagrangian lam mu y := P.objective_le_lagrangian mu hlam hy
    _ ≤ P.lagrangian lam mu x := hmax hy
    _ = P.objective x := P.lagrangian_eq_objective mu hcs hx

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- KKT conditions at `x` with multipliers `lam` and `mu`: feasibility, stationarity of the
Lagrangian, dual feasibility and complementary slackness. -/
structure IsKKTPoint (lam : I → ℝ) (mu : J → ℝ) (x : X) : Prop where
  /-- The point satisfies every constraint. -/
  feasible : x ∈ P.feasible
  /-- The Lagrangian has derivative zero at the point. -/
  stationary : HasFDerivAt (P.lagrangian lam mu) (0 : StrongDual ℝ X) x
  /-- Inequality multipliers are nonnegative; equality multipliers are unrestricted. -/
  nonneg : ∀ i, 0 ≤ lam i
  /-- Each inactive inequality constraint has a zero multiplier. -/
  complementary : ∀ i, lam i * P.ineq i x = 0

/-- The Lagrangian's derivative is the multiplier-weighted sum of the derivatives of the
objective and the constraints. -/
theorem hasFDerivAt_lagrangian {x : X} {f' : StrongDual ℝ X} {g' : I → StrongDual ℝ X}
    {h' : J → StrongDual ℝ X} (hf : HasFDerivAt P.objective f' x)
    (hg : ∀ i, HasFDerivAt (P.ineq i) (g' i) x) (hh : ∀ j, HasFDerivAt (P.eq j) (h' j) x)
    (lam : I → ℝ) (mu : J → ℝ) :
    HasFDerivAt (P.lagrangian lam mu) (f' + ∑ i, lam i • g' i + ∑ j, mu j • h' j) x :=
  (hf.add (HasFDerivAt.fun_sum fun i _ ↦ (hg i).const_mul (lam i))).add
    (HasFDerivAt.fun_sum fun j _ ↦ (hh j).const_mul (mu j))

/-- Multipliers are cardinal. At a KKT point where the objective is Fréchet differentiable, a
transformation with derivative `d > 0` at the objective value gives a KKT point of the
transformed program with both multiplier families multiplied by `d`.

Differentiability of the objective is a genuine hypothesis: stationarity of the Lagrangian does
not imply it. With `f 0 = 0`, `f x = 1` for `x ≠ 0`, equality constraint `h = -f` and multiplier
`1`, the Lagrangian vanishes identically, but for `φ t = t + t ^ 3` (slope `1` at `0`) the
transformed Lagrangian `(f x) ^ 3` is discontinuous at `0`. -/
theorem IsKKTPoint.mapObjective {lam : I → ℝ} {mu : J → ℝ} {x : X} {f' : StrongDual ℝ X}
    {φ : ℝ → ℝ} {d : ℝ} (h : P.IsKKTPoint lam mu x) (hf : HasFDerivAt P.objective f' x)
    (hφ : HasDerivAt φ d (P.objective x)) (hd : 0 < d) :
    (P.mapObjective φ).IsKKTPoint (d • lam) (d • mu) x := by
  refine ⟨h.feasible, ?_, fun i ↦ mul_nonneg hd.le (h.nonneg i), fun i ↦ ?_⟩
  · -- The new Lagrangian is `φ ∘ f + d • (L - f)`.
    have hrest : HasFDerivAt (fun y ↦ P.lagrangian lam mu y - P.objective y) (0 - f') x :=
      h.stationary.sub hf
    have hcomp : HasFDerivAt (φ ∘ P.objective) (d • f') x := by
      exact hφ.comp_hasFDerivAt x hf
    have hsum := hcomp.add (hrest.const_smul d)
    have heq : (P.mapObjective φ).lagrangian (d • lam) (d • mu) =
        fun y ↦ (φ ∘ P.objective) y + d • (P.lagrangian lam mu y - P.objective y) := by
      funext y
      simp only [lagrangian, mapObjective_objective, mapObjective_ineq, mapObjective_eq,
        Pi.smul_apply, smul_eq_mul, Function.comp_apply]
      rw [mul_sub, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      simp only [mul_assoc]
      ring
    rw [heq]
    convert hsum using 1
    simp
  · simp only [Pi.smul_apply, smul_eq_mul, mapObjective_ineq, mul_assoc, h.complementary i,
      mul_zero]

end Lagrangian

end ConstrainedProgram

end MathEconLib.Optimization
