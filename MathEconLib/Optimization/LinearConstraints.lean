/-
Copyright (c) 2026 Alexis Akira Toda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexis Akira Toda
-/
module

public import MathEconLib.Optimization.Basic
public import MathEconLib.ForMathlib.LinearAlgebra.Farkas
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# KKT conditions with linear constraints

When every constraint of a program is a continuous affine function, the KKT conditions are
necessary at every local solution where the objective has a derivative. No constraint
qualification is needed.

The proof is the one in EME Chapter 4. Moving from a local solution `x` in a direction `d` that
keeps the binding inequality constraints nonnegative and the equality constraints at zero stays
feasible for a while, because the constraints are affine. So the derivative of the objective is
nonpositive in every such direction, and Farkas' lemma
(`Module.Dual.exists_nonneg_sum_add_sum_eq_of_forall_nonneg`) turns this into multipliers.

## Main definitions

* `ConstrainedProgram.HasAffineConstraints`: every constraint is `x ↦ a x + b` with `a`
  a continuous linear functional.

## Main statements

* `ConstrainedProgram.IsLocalSolution.fderiv_nonpos_of_affine`: at a local solution, the derivative
  of the objective is nonpositive in every direction that keeps the binding constraints feasible.
* `ConstrainedProgram.IsLocalSolution.exists_isKKTPoint_of_affine`: KKT multipliers exist at
  every local solution with a derivative.
* `ConstrainedProgram.mem_solutions_exists_isKKTPoint_of_affine`: the same at global solutions.

## References

* Alexis Akira Toda (2025), *Essential Mathematics for Economics*, CRC Press,
  [DOI: 10.1201/9781032698953](https://doi.org/10.1201/9781032698953), Chapter 4.
* Roadmap item MM2 of [MathEconLib #869](https://github.com/matheconlib/matheconlib/issues/869).
-/

@[expose] public section

namespace MathEconLib.Optimization

namespace ConstrainedProgram

open Filter Topology

variable {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (P : ConstrainedProgram X I J)

/-- Every inequality and equality constraint is a continuous affine function `x ↦ a x + b`. -/
def HasAffineConstraints : Prop :=
  (∀ i, ∃ (a : StrongDual ℝ X) (b : ℝ), ∀ x, P.ineq i x = a x + b) ∧
    ∀ j, ∃ (a : StrongDual ℝ X) (b : ℝ), ∀ x, P.eq j x = a x + b

variable {P}

/-- With affine constraints, moving from a feasible point in a direction that keeps the binding
inequality constraints nonnegative and the equality constraints at zero stays feasible for small
positive steps. -/
theorem eventually_add_smul_mem_feasible_of_affine [Finite I] {a : I → StrongDual ℝ X}
    {b : I → ℝ} {c : J → StrongDual ℝ X} {e : J → ℝ} (hg : ∀ i x, P.ineq i x = a i x + b i)
    (hh : ∀ j x, P.eq j x = c j x + e j) {x d : X} (hx : x ∈ P.feasible)
    (hda : ∀ i ∈ P.active x, 0 ≤ a i d) (hdc : ∀ j, c j d = 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • d ∈ P.feasible := by
  have hg' : ∀ i (t : ℝ), P.ineq i (x + t • d) = P.ineq i x + t * a i d := fun i t ↦ by
    simp only [hg, map_add, map_smul, smul_eq_mul]
    ring
  have hh' : ∀ j (t : ℝ), P.eq j (x + t • d) = 0 := fun j t ↦ by
    rw [hh, map_add, map_smul, hdc j, smul_zero, add_zero, ← hh, hx.2 j]
  refine (eventually_all.2 fun i ↦ ?_).mono fun t ht ↦ ⟨ht, fun j ↦ hh' j t⟩
  simp only [hg']
  by_cases hi : P.ineq i x = 0
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [hi, zero_add]
    exact mul_nonneg ht.le (hda i hi)
  · have hpos : 0 < P.ineq i x := lt_of_le_of_ne (hx.1 i) (Ne.symm hi)
    have hcont : Tendsto (fun t : ℝ ↦ P.ineq i x + t * a i d) (𝓝 0) (𝓝 (P.ineq i x)) := by
      simpa using (continuous_const.add (continuous_id.mul continuous_const)).tendsto
        (0 : ℝ) (f := fun t : ℝ ↦ P.ineq i x + t * a i d)
    exact ((hcont.eventually (lt_mem_nhds hpos)).mono fun _ h ↦ h.le).filter_mono
      nhdsWithin_le_nhds

/-- **First-order condition along feasible directions.** At a local solution of a program with
affine constraints, the derivative of the objective is nonpositive in every direction that keeps
the binding inequality constraints nonnegative and the equality constraints at zero. -/
theorem IsLocalSolution.fderiv_nonpos_of_affine [Finite I] {a : I → StrongDual ℝ X}
    {b : I → ℝ} {c : J → StrongDual ℝ X} {e : J → ℝ} (hg : ∀ i x, P.ineq i x = a i x + b i)
    (hh : ∀ j x, P.eq j x = c j x + e j) {x : X} (hx : P.IsLocalSolution x)
    {f' : StrongDual ℝ X} (hf : HasFDerivAt P.objective f' x) {d : X}
    (hda : ∀ i ∈ P.active x, 0 ≤ a i d) (hdc : ∀ j, c j d = 0) : f' d ≤ 0 :=
  hx.2.hasFDerivWithinAt_nonpos hf.hasFDerivWithinAt <| mem_posTangentConeAt_of_frequently_mem
    (eventually_add_smul_mem_feasible_of_affine hg hh hx.1 hda hdc).frequently

variable [Fintype I] [Fintype J]

/-- The Lagrangian of a program with affine constraints has derivative
`f' + ∑ λᵢ aᵢ + ∑ μⱼ cⱼ`. -/
theorem hasFDerivAt_lagrangian_of_affine {a : I → StrongDual ℝ X} {b : I → ℝ}
    {c : J → StrongDual ℝ X} {e : J → ℝ} (hg : ∀ i x, P.ineq i x = a i x + b i)
    (hh : ∀ j x, P.eq j x = c j x + e j) {x : X} {f' : StrongDual ℝ X}
    (hf : HasFDerivAt P.objective f' x) (lam : I → ℝ) (mu : J → ℝ) :
    HasFDerivAt (P.lagrangian lam mu) (f' + ∑ i, lam i • a i + ∑ j, mu j • c j) x := by
  have heq : P.lagrangian lam mu =
      fun y ↦ P.objective y + ∑ i, lam i * (a i y + b i) + ∑ j, mu j * (c j y + e j) := by
    funext y
    simp [lagrangian, hg, hh]
  rw [heq]
  refine (hf.add (HasFDerivAt.fun_sum fun i _ ↦ ?_)).add (HasFDerivAt.fun_sum fun j _ ↦ ?_)
  · exact ((a i).hasFDerivAt.add_const (b i)).const_mul (lam i)
  · exact ((c j).hasFDerivAt.add_const (e j)).const_mul (mu j)

/-- **KKT theorem with linear constraints**. At a local solution of a program
whose constraints are continuous affine functions, if the objective has a derivative then there
are KKT multipliers: nonnegative for the inequality constraints, zero on the slack ones, and
making the Lagrangian stationary. No constraint qualification is needed. -/
theorem IsLocalSolution.exists_isKKTPoint_of_affine' {a : I → StrongDual ℝ X} {b : I → ℝ}
    {c : J → StrongDual ℝ X} {e : J → ℝ} (hg : ∀ i x, P.ineq i x = a i x + b i)
    (hh : ∀ j x, P.eq j x = c j x + e j) {x : X} (hx : P.IsLocalSolution x)
    {f' : StrongDual ℝ X} (hf : HasFDerivAt P.objective f' x) :
    ∃ lam mu, P.IsKKTPoint lam mu x := by
  classical
  let s : Finset I := Finset.univ.filter (P.ineq · x = 0)
  obtain ⟨lam, mu, hlam, hsum⟩ := Module.Dual.exists_nonneg_sum_add_sum_eq_of_forall_nonneg s
    (fun i ↦ (a i : X →ₗ[ℝ] ℝ)) (fun j ↦ (c j : X →ₗ[ℝ] ℝ)) (-f' : X →ₗ[ℝ] ℝ)
    fun d hda hdc ↦ by
      have := hx.fderiv_nonpos_of_affine hg hh hf (d := d)
        (fun i hi ↦ hda i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)) hdc
      simpa using this
  let lam' : I → ℝ := fun i ↦ if P.ineq i x = 0 then lam i else 0
  refine ⟨lam', mu, ⟨hx.1, ?_, fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · convert hasFDerivAt_lagrangian_of_affine hg hh hf lam' mu using 1
    ext d
    have hd := LinearMap.congr_fun hsum d
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, smul_eq_mul, LinearMap.neg_apply] at hd
    simp only [zero_apply, add_apply, sum_apply, smul_apply, smul_eq_mul]
    have hs : ∑ i, lam' i * a i d = ∑ i ∈ s, lam i * a i d := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : P.ineq i x = 0 <;> simp [lam', h]
    rw [hs]
    linarith
  · dsimp only [lam']
    split_ifs
    · exact hlam i
    · exact le_rfl
  · dsimp only [lam']
    split_ifs with h
    · rw [h, mul_zero]
    · rw [zero_mul]

/-- **KKT theorem with linear constraints**, for a program with `HasAffineConstraints`. -/
theorem IsLocalSolution.exists_isKKTPoint_of_affine (hP : P.HasAffineConstraints) {x : X}
    (hx : P.IsLocalSolution x) {f' : StrongDual ℝ X} (hf : HasFDerivAt P.objective f' x) :
    ∃ lam mu, P.IsKKTPoint lam mu x := by
  choose a b hg using hP.1
  choose c e hh using hP.2
  exact hx.exists_isKKTPoint_of_affine' hg hh hf

/-- Global solutions of a program with affine constraints are KKT points. -/
theorem mem_solutions_exists_isKKTPoint_of_affine (hP : P.HasAffineConstraints) {x : X}
    (hx : x ∈ P.solutions) {f' : StrongDual ℝ X} (hf : HasFDerivAt P.objective f' x) :
    ∃ lam mu, P.IsKKTPoint lam mu x :=
  (P.isLocalSolution_of_mem_solutions hx).exists_isKKTPoint_of_affine hP hf

end ConstrainedProgram

end MathEconLib.Optimization
