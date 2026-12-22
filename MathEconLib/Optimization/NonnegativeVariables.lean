/-
Copyright (c) 2026 Alexis Akira Toda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexis Akira Toda
-/
module

public import MathEconLib.Optimization.LinearConstraints

/-!
# Dropping nonnegativity constraints from the KKT conditions

Many economic programs choose a vector `x : N → ℝ` subject to `x ≥ 0` and other constraints.
Giving each `xₙ ≥ 0` its own multiplier `νₙ` is wasteful: stationarity forces
`νₙ = -∂L/∂xₙ`, where `L` is the Lagrangian of the other constraints. Eliminating `νₙ` gives
the familiar form

  `∂L/∂xₙ ≤ 0` and `xₙ ∂L/∂xₙ = 0` for every `n`,

so a coordinate at an interior value has a zero partial derivative, and a coordinate at zero
has a nonpositive one.

## Main definitions

* `ConstrainedProgram.withNonneg`: add the constraints `0 ≤ x n` to a program on `N → ℝ`.
* `ConstrainedProgram.IsKKTPointNonneg`: the KKT conditions with the nonnegativity
  multipliers eliminated.

## Main statements

* `ConstrainedProgram.exists_isKKTPoint_withNonneg_iff`: KKT for `P.withNonneg` with some
  nonnegativity multipliers is equivalent to `IsKKTPointNonneg` for `P`.
* `ConstrainedProgram.IsLocalSolution.isKKTPointNonneg_of_affine`: with affine constraints,
  every local solution of `P.withNonneg` with a derivative satisfies the reduced conditions.

## References

* Alexis Akira Toda (2025), *Essential Mathematics for Economics*, CRC Press,
  [DOI: 10.1201/9781032698953](https://doi.org/10.1201/9781032698953), Chapter 4.
* Roadmap item MM2 of [MathEconLib #869](https://github.com/matheconlib/matheconlib/issues/869).
-/

@[expose] public section

namespace MathEconLib.Optimization

namespace ConstrainedProgram

variable {N I J : Type*}

/-- The program with the extra constraints `0 ≤ x n` for every coordinate `n`. -/
def withNonneg (P : ConstrainedProgram (N → ℝ) I J) : ConstrainedProgram (N → ℝ) (I ⊕ N) J where
  objective := P.objective
  ineq := Sum.elim P.ineq fun n x ↦ x n
  eq := P.eq

variable (P : ConstrainedProgram (N → ℝ) I J)

@[simp] theorem withNonneg_objective : P.withNonneg.objective = P.objective := rfl

@[simp] theorem withNonneg_ineq_inl (i : I) : P.withNonneg.ineq (.inl i) = P.ineq i := rfl

@[simp] theorem withNonneg_ineq_inr (n : N) (x : N → ℝ) : P.withNonneg.ineq (.inr n) x = x n :=
  rfl

@[simp] theorem withNonneg_eq : P.withNonneg.eq = P.eq := rfl

theorem mem_feasible_withNonneg_iff {x : N → ℝ} :
    x ∈ P.withNonneg.feasible ↔ x ∈ P.feasible ∧ ∀ n, 0 ≤ x n := by
  simp only [feasible, Set.mem_ofPred_eq, Sum.forall, withNonneg_ineq_inl, withNonneg_ineq_inr,
    withNonneg_eq]
  tauto

variable [Fintype N] [Fintype I] [Fintype J]

theorem lagrangian_withNonneg (lam : I → ℝ) (nu : N → ℝ) (mu : J → ℝ) (x : N → ℝ) :
    P.withNonneg.lagrangian (Sum.elim lam nu) mu x = P.lagrangian lam mu x + ∑ n, nu n * x n := by
  simp only [lagrangian, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, withNonneg_objective,
    withNonneg_ineq_inl, withNonneg_ineq_inr, withNonneg_eq]
  ring

omit [Fintype I] [Fintype J] in
theorem hasAffineConstraints_withNonneg {P : ConstrainedProgram (N → ℝ) I J}
    (hP : P.HasAffineConstraints) : P.withNonneg.HasAffineConstraints := by
  refine ⟨Sum.rec (fun i ↦ ?_) fun n ↦ ⟨ContinuousLinearMap.proj n, 0, fun x ↦ by simp⟩, hP.2⟩
  obtain ⟨a, b, h⟩ := hP.1 i
  exact ⟨a, b, h⟩

variable [DecidableEq N]

/-- KKT conditions with the nonnegativity multipliers eliminated: the partial derivatives of
the Lagrangian of the remaining constraints are nonpositive, and zero at each positive
coordinate. -/
structure IsKKTPointNonneg (lam : I → ℝ) (mu : J → ℝ) (x : N → ℝ) : Prop where
  /-- The point satisfies the constraints of `P`. -/
  feasible : x ∈ P.feasible
  /-- The point is nonnegative. -/
  nonneg_coord : ∀ n, 0 ≤ x n
  /-- The Lagrangian of `P` is differentiable at the point. -/
  differentiableAt : DifferentiableAt ℝ (P.lagrangian lam mu) x
  /-- Each partial derivative of the Lagrangian is nonpositive. -/
  fderiv_single_nonpos : ∀ n, fderiv ℝ (P.lagrangian lam mu) x (Pi.single n 1) ≤ 0
  /-- Each partial derivative of the Lagrangian vanishes where the coordinate is positive. -/
  complementary_coord : ∀ n, x n * fderiv ℝ (P.lagrangian lam mu) x (Pi.single n 1) = 0
  /-- Inequality multipliers are nonnegative. -/
  nonneg : ∀ i, 0 ≤ lam i
  /-- Each inactive inequality constraint has a zero multiplier. -/
  complementary : ∀ i, lam i * P.ineq i x = 0

omit [DecidableEq N] in
/-- The derivative of `x ↦ ∑ νₙ xₙ`. -/
private theorem hasFDerivAt_sum_mul_coord (nu : N → ℝ) (x : N → ℝ) :
    HasFDerivAt (fun y : N → ℝ ↦ ∑ n, nu n * y n)
      (∑ n, nu n • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : N ↦ ℝ) n) x :=
  HasFDerivAt.fun_sum fun n _ ↦ (hasFDerivAt_apply n x).const_mul (nu n)

/-- **Eliminating nonnegativity multipliers.** A point is a KKT point of `P.withNonneg` for some
multipliers on the constraints `0 ≤ x n` if and only if it satisfies the reduced conditions
`IsKKTPointNonneg`. The eliminated multipliers are `νₙ = -∂L/∂xₙ`. -/
theorem exists_isKKTPoint_withNonneg_iff {lam : I → ℝ} {mu : J → ℝ} {x : N → ℝ} :
    (∃ nu, P.withNonneg.IsKKTPoint (Sum.elim lam nu) mu x) ↔ P.IsKKTPointNonneg lam mu x := by
  have hL : ∀ nu, P.withNonneg.lagrangian (Sum.elim lam nu) mu =
      fun y ↦ P.lagrangian lam mu y + ∑ n, nu n * y n := fun nu ↦
    funext (P.lagrangian_withNonneg lam nu mu)
  constructor
  · rintro ⟨nu, h⟩
    have hfeas := (P.mem_feasible_withNonneg_iff).1 h.feasible
    have hst := h.stationary
    rw [hL] at hst
    -- The Lagrangian of `P` is the full Lagrangian minus `∑ νₙ yₙ`.
    have hD : HasFDerivAt (P.lagrangian lam mu)
        (0 - ∑ n, nu n • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : N ↦ ℝ) n) x := by
      convert hst.sub (hasFDerivAt_sum_mul_coord nu x) using 1
      funext y
      simp
    have hpart : ∀ n, fderiv ℝ (P.lagrangian lam mu) x (Pi.single n 1) = -nu n := fun n ↦ by
      rw [hD.fderiv]
      simp [Pi.single_apply]
    refine ⟨hfeas.1, hfeas.2, hD.differentiableAt, fun n ↦ ?_, fun n ↦ ?_,
      fun i ↦ h.nonneg (.inl i), fun i ↦ h.complementary (.inl i)⟩
    · rw [hpart, neg_nonpos]
      exact h.nonneg (.inr n)
    · have := h.complementary (.inr n)
      simp only [Sum.elim_inr, withNonneg_ineq_inr] at this
      rw [hpart]
      linarith
  · intro h
    set L' := fderiv ℝ (P.lagrangian lam mu) x
    let nu : N → ℝ := fun n ↦ -L' (Pi.single n 1)
    refine ⟨nu, (P.mem_feasible_withNonneg_iff).2 ⟨h.feasible, h.nonneg_coord⟩, ?_, ?_, ?_⟩
    · have hdecomp : ∀ v : N → ℝ, L' v = ∑ n, v n * L' (Pi.single n 1) := fun v ↦ by
        conv_lhs => rw [← Finset.univ_sum_single v]
        rw [map_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hs : Pi.single n (v n) = v n • (Pi.single n 1 : N → ℝ) := by
          simpa only [smul_eq_mul, mul_one] using Pi.single_smul' n (v n) (1 : ℝ)
        rw [hs, map_smul, smul_eq_mul]
      rw [hL]
      convert h.differentiableAt.hasFDerivAt.add (hasFDerivAt_sum_mul_coord nu x) using 1
      ext v
      simp only [zero_apply, add_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, nu]
      rw [hdecomp v, ← Finset.sum_add_distrib]
      exact (Finset.sum_eq_zero fun n _ ↦ by ring).symm
    · rintro (i | n)
      · exact h.nonneg i
      · simpa [nu] using h.fderiv_single_nonpos n
    · rintro (i | n)
      · exact h.complementary i
      · simp only [Sum.elim_inr, withNonneg_ineq_inr, nu, neg_mul, neg_eq_zero]
        rw [mul_comm]
        exact h.complementary_coord n

/-- **KKT with nonnegativity constraints dropped.** If `P` has affine constraints, then every
local solution of `P.withNonneg` where the objective has a derivative satisfies the reduced
conditions `∂L/∂xₙ ≤ 0` and `xₙ ∂L/∂xₙ = 0` for some multipliers. -/
theorem IsLocalSolution.isKKTPointNonneg_of_affine {P : ConstrainedProgram (N → ℝ) I J}
    (hP : P.HasAffineConstraints) {x : N → ℝ} (hx : P.withNonneg.IsLocalSolution x)
    {f' : StrongDual ℝ (N → ℝ)} (hf : HasFDerivAt P.objective f' x) :
    ∃ lam mu, P.IsKKTPointNonneg lam mu x := by
  obtain ⟨lam, mu, h⟩ := hx.exists_isKKTPoint_of_affine (hasAffineConstraints_withNonneg hP) hf
  refine ⟨fun i ↦ lam (.inl i), mu, (P.exists_isKKTPoint_withNonneg_iff).1 ⟨fun n ↦ lam (.inr n),
    ?_⟩⟩
  convert h
  ext (i | n) <;> rfl

end ConstrainedProgram

end MathEconLib.Optimization
