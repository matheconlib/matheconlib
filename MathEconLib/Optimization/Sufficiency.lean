/-
Copyright (c) 2026 Alexis Akira Toda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexis Akira Toda
-/
module

public import MathEconLib.Optimization.Basic
public import MathEconLib.ForMathlib.Analysis.Convex.FirstOrder
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Sufficiency of the KKT conditions for quasiconcave and concave programs

A KKT point `x` with a quasiconcave objective `f` is optimal under further conditions on `f` and on
the constraints that matter. There are two versions.

* **Global** (`IsKKTPoint.mem_solutions_of_quasiconcaveOn`). Let `D` be a convex neighborhood of `x`
  containing the feasible set. If `f` is quasiconcave and continuous on `D` and has a nonzero
  derivative at `x`, then `x` is a global solution.
* **Restricted** (`IsKKTPoint.isMaxOn_of_quasiconcaveOn`). Let `D` be any convex set containing `x`,
  possibly on its boundary. If `f` is quasiconcave and continuous on `D` and its derivative `f'` at
  `x` within `D` satisfies `f' (z - x) < 0` for some `z ∈ D`, then `x` maximizes `f` over the
  feasible points in `D`. Here `f' ≠ 0` would not suffice: it can hold while `f'` vanishes along
  every direction in `D`.

Both versions assume that each inequality constraint with a nonzero multiplier is quasiconcave on
`D`, and that each signed equality constraint `μⱼ hⱼ` is quasiconcave on `D`. The sign matters: a
concave `hⱼ` can fail this condition when `μⱼ < 0`. Affine equality constraints satisfy it for
either sign.

The global version is the maximization form of EME Theorem 12.9. For an objective concave on `D`,
the derivative may vanish and continuity is not assumed (EME Theorem 12.8).

The proof has two steps.

1. **The variational inequality.** On the feasible set the objective lies below the Lagrangian,
   with equality at `x`. The Lagrangian is stationary at `x`, so the derivative `f'` of the
   objective is nonpositive in every direction tangent to the feasible set. If the feasible part
   of `D` is star-shaped at `x`, then `f' (y - x) ≤ 0` for every feasible `y ∈ D`.
2. **From derivatives to values.** `QuasiconcaveOn.le_of_hasFDerivWithinAt_nonpos` turns
   `f' (y - x) ≤ 0` into `f y ≤ f x`, given a point `z` of the domain, feasible or not, with
   `f' (z - x) < 0`. When `f' = λ p` for a price vector `p` and `λ > 0`, this is the cheaper-point
   condition `p z < p x` of consumer theory. If the domain is a neighborhood of `x`, it is
   equivalent to `f' ≠ 0`.

## Comparison with EME Theorem 12.9

* The Slater condition is not assumed. EME uses the Slater point `x₀` only to obtain
  `x₁ = x₀ + ε ∇f(x)` with `⟨∇f(x), x₁ - x⟩ > 0` (for minimization), and `x₀ = x` already works.
* The constraints need not be differentiable, only the Lagrangian (part of `IsKKTPoint`) and the
  objective at `x`. The objective need only be continuous elsewhere.
* Only inequality constraints with a nonzero multiplier need be quasiconcave. Equality constraints
  need not be affine: it suffices that each `μⱼ hⱼ` be quasiconcave. Alternatively, no condition is
  put on individual constraints if the feasible part of `D` is star-shaped at `x`, for example
  convex.
* The objective and constraints need these properties only on a convex set `D`, such as the positive
  orthant. The conclusion then concerns feasible points in `D`.
* The carrier is any real normed space.

The condition on the derivative cannot be dropped: maximizing `x ^ 3` on `[-1, 1]` has a KKT point
at `0`.

## Main statements

* `ConstrainedProgram.IsKKTPoint.apply_nonpos_of_mem_posTangentConeAt`: step 1 for tangent
  directions.
* `ConstrainedProgram.IsKKTPoint.isMaxOn_of_quasiconcaveOn`: sufficiency on a convex set `D`.
* `ConstrainedProgram.IsKKTPoint.isMaxOn_of_quasiconcaveOn_of_starConvex`: the same with the
  feasible part of `D` star-shaped at `x` in place of quasiconcave constraints.
* `ConstrainedProgram.IsKKTPoint.mem_solutions_of_quasiconcaveOn`: a KKT point with a nonzero
  objective derivative is a global solution.
* `ConstrainedProgram.IsKKTPoint.mem_solutions_of_quasiconcaveOn_univ`: EME Theorem 12.9 without
  the Slater condition.
* `ConstrainedProgram.IsKKTPoint.isMaxOn_of_concaveOn`,
  `ConstrainedProgram.IsKKTPoint.isMaxOn_of_concaveOn_of_starConvex`,
  `ConstrainedProgram.IsKKTPoint.mem_solutions_of_concaveOn`: concave objectives, with no condition
  on the derivative.

## References

* Alexis Akira Toda (2025), *Essential Mathematics for Economics*, CRC Press,
  [DOI: 10.1201/9781032698953](https://doi.org/10.1201/9781032698953), Proposition 11.10 and
  Theorems 12.8 and 12.9.
* Kenneth J. Arrow and Alain C. Enthoven (1961), *Quasi-Concave Programming*,
  *Econometrica* **29**(4), 779–800. [DOI: 10.2307/1911819](https://doi.org/10.2307/1911819).
* Roadmap item MM4 of [MathEconLib #869](https://github.com/matheconlib/matheconlib/issues/869).
-/

@[expose] public section

open Set Topology

namespace MathEconLib.Optimization.ConstrainedProgram

variable {X I J : Type*} [Fintype I] [Fintype J] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {P : ConstrainedProgram X I J} {lam : I → ℝ} {mu : J → ℝ} {D : Set X} {x : X}
  {f' : StrongDual ℝ X}

/-- At a KKT point the derivative of the objective is nonpositive in every direction tangent to the
set where the objective is at most the Lagrangian. That set contains every feasible point of `D`,
so this covers the directions tangent to the feasible set. The constraints need not be
differentiable. -/
theorem IsKKTPoint.apply_nonpos_of_mem_posTangentConeAt (h : P.IsKKTPoint lam mu x)
    (hf : HasFDerivWithinAt P.objective f' D x) {v : X}
    (hv : v ∈ posTangentConeAt {y ∈ D | P.objective y ≤ P.lagrangian lam mu y} x) : f' v ≤ 0 := by
  have hmax : IsLocalMaxOn (fun y ↦ P.objective y - P.lagrangian lam mu y)
      {y ∈ D | P.objective y ≤ P.lagrangian lam mu y} x := by
    refine IsMaxOn.isLocalMaxOn fun y hy ↦ ?_
    simpa [P.lagrangian_eq_objective mu h.complementary h.feasible] using hy.2
  simpa using hmax.hasFDerivWithinAt_nonpos
    ((hf.mono (sep_subset _ _)).sub h.stationary.hasFDerivWithinAt) hv

/-- The variational inequality at a KKT point: if the feasible part of `D` is star-shaped at `x`,
then the derivative of the objective is nonpositive towards each of its points. -/
theorem IsKKTPoint.apply_sub_nonpos_of_starConvex (h : P.IsKKTPoint lam mu x)
    (hf : HasFDerivWithinAt P.objective f' D x) (hS : StarConvex ℝ x (P.feasible ∩ D))
    {y : X} (hy : y ∈ P.feasible ∩ D) : f' (y - x) ≤ 0 :=
  h.apply_nonpos_of_mem_posTangentConeAt hf <| sub_mem_posTangentConeAt_of_segment_subset <|
    (hS.segment_subset hy).trans fun _ hz ↦
      ⟨hz.2, P.objective_le_lagrangian mu h.nonneg hz.1⟩

/-- The variational inequality at a KKT point whose relevant constraints are quasiconcave on `D`:
the inequality constraints with a nonzero multiplier, and each `μⱼ hⱼ`. The other inequality
constraints are arbitrary, so the feasible set need not be convex. -/
theorem IsKKTPoint.apply_sub_nonpos_of_quasiconcaveOn (h : P.IsKKTPoint lam mu x)
    (hf : HasFDerivWithinAt P.objective f' D x) (hD : Convex ℝ D) (hx : x ∈ D)
    (hg : ∀ i, lam i ≠ 0 → QuasiconcaveOn ℝ D (P.ineq i))
    (hh : ∀ j, QuasiconcaveOn ℝ D fun y ↦ mu j * P.eq j y)
    {y : X} (hy : y ∈ P.feasible ∩ D) : f' (y - x) ≤ 0 := by
  refine h.apply_nonpos_of_mem_posTangentConeAt hf <|
    sub_mem_posTangentConeAt_of_segment_subset fun z hz ↦ ?_
  have hzD : z ∈ D := hD.segment_subset hx hy.2 hz
  have hineq : 0 ≤ ∑ i, lam i * P.ineq i z := Finset.sum_nonneg fun i _ ↦ by
    by_cases hi : lam i = 0
    · simp [hi]
    · exact mul_nonneg (h.nonneg i)
        (((hg i hi) 0).segment_subset ⟨hx, h.feasible.1 i⟩ ⟨hy.2, hy.1.1 i⟩ hz).2
  have heq : 0 ≤ ∑ j, mu j * P.eq j z := Finset.sum_nonneg fun j _ ↦
    ((hh j 0).segment_subset ⟨hx, by simp [h.feasible.2 j]⟩ ⟨hy.2, by simp [hy.1.2 j]⟩ hz).2
  refine ⟨hzD, ?_⟩
  simp only [lagrangian]
  linarith

/-! ### Quasiconcave objectives -/

/-- **Sufficiency of the KKT conditions for quasiconcave programs**, on a convex set `D`. A KKT
point `x ∈ D` maximizes the objective over the feasible points of `D` if the objective is
quasiconcave and continuous on `D`, the relevant constraints are quasiconcave on `D`, and the
derivative of the objective is negative towards some `z ∈ D`, which need not be feasible. -/
theorem IsKKTPoint.isMaxOn_of_quasiconcaveOn (h : P.IsKKTPoint lam mu x)
    (hquasi : QuasiconcaveOn ℝ D P.objective) (hcont : ContinuousOn P.objective D)
    (hf : HasFDerivWithinAt P.objective f' D x) (hx : x ∈ D) (hz : ∃ z ∈ D, f' (z - x) < 0)
    (hg : ∀ i, lam i ≠ 0 → QuasiconcaveOn ℝ D (P.ineq i))
    (hh : ∀ j, QuasiconcaveOn ℝ D fun y ↦ mu j * P.eq j y) :
    IsMaxOn P.objective (P.feasible ∩ D) x := by
  obtain ⟨z, hzD, hfz⟩ := hz
  exact fun y hy ↦ hquasi.le_of_hasFDerivWithinAt_nonpos hcont hf hx hy.2 hzD hfz
    (h.apply_sub_nonpos_of_quasiconcaveOn hf hquasi.convex hx hg hh hy)

/-- Sufficiency of the KKT conditions for a quasiconcave objective when the feasible part of `D` is
star-shaped at the KKT point, for example convex. Nothing is assumed about individual
constraints. -/
theorem IsKKTPoint.isMaxOn_of_quasiconcaveOn_of_starConvex (h : P.IsKKTPoint lam mu x)
    (hquasi : QuasiconcaveOn ℝ D P.objective) (hcont : ContinuousOn P.objective D)
    (hf : HasFDerivWithinAt P.objective f' D x) (hx : x ∈ D) (hz : ∃ z ∈ D, f' (z - x) < 0)
    (hS : StarConvex ℝ x (P.feasible ∩ D)) :
    IsMaxOn P.objective (P.feasible ∩ D) x := by
  obtain ⟨z, hzD, hfz⟩ := hz
  exact fun y hy ↦ hquasi.le_of_hasFDerivWithinAt_nonpos hcont hf hx hy.2 hzD hfz
    (h.apply_sub_nonpos_of_starConvex hf hS hy)

/-- A KKT point with a nonzero objective derivative solves a quasiconcave program. The hypotheses
hold on a neighborhood `D` of the point that contains the feasible set. -/
theorem IsKKTPoint.mem_solutions_of_quasiconcaveOn (h : P.IsKKTPoint lam mu x)
    (hquasi : QuasiconcaveOn ℝ D P.objective) (hcont : ContinuousOn P.objective D)
    (hf : HasFDerivAt P.objective f' x) (hf' : f' ≠ 0) (hD : D ∈ 𝓝 x) (hsub : P.feasible ⊆ D)
    (hg : ∀ i, lam i ≠ 0 → QuasiconcaveOn ℝ D (P.ineq i))
    (hh : ∀ j, QuasiconcaveOn ℝ D fun y ↦ mu j * P.eq j y) : x ∈ P.solutions := by
  have hmax := h.isMaxOn_of_quasiconcaveOn hquasi hcont hf.hasFDerivWithinAt (mem_of_mem_nhds hD)
    (exists_mem_apply_sub_neg_of_mem_nhds hD hf') hg hh
  rw [inter_eq_left.2 hsub] at hmax
  exact P.mem_solutions_iff.2 ⟨h.feasible, hmax⟩

/-- EME Theorem 12.9 in maximization form, without the Slater condition: if the objective and the
inequality constraints are quasiconcave on the whole space, the equality constraints are quasilinear
(in particular affine, by `AffineMap.quasilinearOn`), and the objective is continuous with a nonzero
derivative at a KKT point, then that point is a global solution. -/
theorem IsKKTPoint.mem_solutions_of_quasiconcaveOn_univ (h : P.IsKKTPoint lam mu x)
    (hquasi : QuasiconcaveOn ℝ univ P.objective) (hcont : Continuous P.objective)
    (hf : HasFDerivAt P.objective f' x) (hf' : f' ≠ 0)
    (hg : ∀ i, QuasiconcaveOn ℝ univ (P.ineq i)) (hh : ∀ j, QuasilinearOn ℝ univ (P.eq j)) :
    x ∈ P.solutions :=
  h.mem_solutions_of_quasiconcaveOn hquasi hcont.continuousOn hf hf' Filter.univ_mem
    (subset_univ _) (fun i _ ↦ hg i) fun j ↦ (hh j).quasiconcaveOn_const_mul (mu j)

/-! ### Concave objectives -/

/-- Sufficiency of the KKT conditions for a concave objective on a convex set `D`. The derivative
may vanish and continuity is not assumed. The constraints need only be quasiconcave, so this
extends EME Theorem 12.8. -/
theorem IsKKTPoint.isMaxOn_of_concaveOn (h : P.IsKKTPoint lam mu x)
    (hconc : ConcaveOn ℝ D P.objective) (hf : HasFDerivWithinAt P.objective f' D x) (hx : x ∈ D)
    (hg : ∀ i, lam i ≠ 0 → QuasiconcaveOn ℝ D (P.ineq i))
    (hh : ∀ j, QuasiconcaveOn ℝ D fun y ↦ mu j * P.eq j y) :
    IsMaxOn P.objective (P.feasible ∩ D) x := fun y hy ↦ by
  have hle := h.apply_sub_nonpos_of_quasiconcaveOn hf hconc.1 hx hg hh hy
  have htan := hconc.sub_le_of_hasLineDerivWithinAt hx hy.2 (hf.hasLineDerivWithinAt (y - x))
  exact sub_nonpos.1 (htan.trans hle)

/-- Sufficiency of the KKT conditions for a concave objective when the feasible part of `D` is
star-shaped at the KKT point. Nothing is assumed about individual constraints, and the derivative
may vanish. -/
theorem IsKKTPoint.isMaxOn_of_concaveOn_of_starConvex (h : P.IsKKTPoint lam mu x)
    (hconc : ConcaveOn ℝ D P.objective) (hf : HasFDerivWithinAt P.objective f' D x) (hx : x ∈ D)
    (hS : StarConvex ℝ x (P.feasible ∩ D)) :
    IsMaxOn P.objective (P.feasible ∩ D) x := fun y hy ↦ by
  have htan := hconc.sub_le_of_hasLineDerivWithinAt hx hy.2 (hf.hasLineDerivWithinAt (y - x))
  exact sub_nonpos.1 (htan.trans (h.apply_sub_nonpos_of_starConvex hf hS hy))

/-- A KKT point of a program with a concave objective and quasiconcave relevant constraints is a
global solution. -/
theorem IsKKTPoint.mem_solutions_of_concaveOn (h : P.IsKKTPoint lam mu x)
    (hconc : ConcaveOn ℝ D P.objective) (hf : HasFDerivWithinAt P.objective f' D x)
    (hsub : P.feasible ⊆ D) (hg : ∀ i, lam i ≠ 0 → QuasiconcaveOn ℝ D (P.ineq i))
    (hh : ∀ j, QuasiconcaveOn ℝ D fun y ↦ mu j * P.eq j y) : x ∈ P.solutions := by
  have hmax := h.isMaxOn_of_concaveOn hconc hf (hsub h.feasible) hg hh
  rw [inter_eq_left.2 hsub] at hmax
  exact P.mem_solutions_iff.2 ⟨h.feasible, hmax⟩

end MathEconLib.Optimization.ConstrainedProgram
