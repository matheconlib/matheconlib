/-
Copyright (c) 2026 Alexis Akira Toda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexis Akira Toda
-/
module

public import MathEconLib.Optimization.Basic
public import MathEconLib.ForMathlib.LinearAlgebra.Farkas

/-!
# The linearizing cone and KKT multipliers

The linearizing cone records the directions allowed by the first-order constraints.
For differentiable data, nonpositivity of the objective derivative on this cone gives KKT
multipliers by the finite algebraic Farkas lemma. Affine programs and constraint qualifications
supply this premise in different ways.

## References

* Alexis Akira Toda (2025), *Essential Mathematics for Economics*, CRC Press,
  [DOI: 10.1201/9781032698953](https://doi.org/10.1201/9781032698953), Chapter 12.
-/

@[expose] public section

namespace MathEconLib.Optimization.ConstrainedProgram

variable {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : ConstrainedProgram X I J}

variable (P) in
/-- The linearizing cone (EME (12.4)): directions that keep every binding inequality constraint
nonnegative and every equality constraint at zero to first order. -/
def linearizingCone (x : X) : Set X :=
  {y | (∀ i ∈ P.active x, 0 ≤ fderiv ℝ (P.ineq i) x y) ∧ ∀ j, fderiv ℝ (P.eq j) x y = 0}

variable [Fintype I] [Fintype J]

/-- If the derivative of the objective is nonpositive on the linearizing cone, Farkas' lemma gives
KKT multipliers. -/
theorem exists_isKKTPoint_of_forall_linearizingCone {x : X} (hx : x ∈ P.feasible)
    (hf : DifferentiableAt ℝ P.objective x) (hg : ∀ i, DifferentiableAt ℝ (P.ineq i) x)
    (hh : ∀ j, DifferentiableAt ℝ (P.eq j) x)
    (hL : ∀ y ∈ P.linearizingCone x, fderiv ℝ P.objective x y ≤ 0) :
    ∃ lam mu, P.IsKKTPoint lam mu x := by
  classical
  set f' := fderiv ℝ P.objective x
  set g' := fun i ↦ fderiv ℝ (P.ineq i) x
  set h' := fun j ↦ fderiv ℝ (P.eq j) x
  let s : Finset I := Finset.univ.filter (P.ineq · x = 0)
  obtain ⟨lam, mu, hlam, hsum⟩ := Module.Dual.exists_nonneg_sum_add_sum_eq_of_forall_nonneg s
    (fun i ↦ (g' i : X →ₗ[ℝ] ℝ)) (fun j ↦ (h' j : X →ₗ[ℝ] ℝ)) (-f' : X →ₗ[ℝ] ℝ)
    fun d hda hdc ↦ by
      have := hL d ⟨fun i hi ↦ hda i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩), hdc⟩
      simpa using this
  let lam' : I → ℝ := fun i ↦ if P.ineq i x = 0 then lam i else 0
  have hL' : HasFDerivAt (P.lagrangian lam' mu) (f' + ∑ i, lam' i • g' i + ∑ j, mu j • h' j) x :=
    P.hasFDerivAt_lagrangian hf.hasFDerivAt (fun i ↦ (hg i).hasFDerivAt)
      (fun j ↦ (hh j).hasFDerivAt) lam' mu
  refine ⟨lam', mu, ⟨hx, ?_, fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · convert hL' using 1
    ext d
    have hd := LinearMap.congr_fun hsum d
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, smul_eq_mul, LinearMap.neg_apply] at hd
    simp only [zero_apply, add_apply,
      sum_apply, smul_apply, smul_eq_mul]
    have hs : ∑ i, lam' i * g' i d = ∑ i ∈ s, lam i * g' i d := by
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

end MathEconLib.Optimization.ConstrainedProgram
