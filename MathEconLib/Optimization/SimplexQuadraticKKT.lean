/-
Copyright (c) 2027 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

public import MathEconLib.Optimization.Basic
public import MathEconLib.Optimization.SimplexQuadratic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic programs over finite distributions as constrained programs

The quadratic program of `MathEconLib.Optimization.SimplexQuadratic` is a
`MathEconLib.Optimization.ConstrainedProgram`, with a nonnegativity constraint for each weight and
one adding-up constraint. Its Karush–Kuhn–Tucker (KKT) multipliers are determined by the multiplier
`t` of the adding-up constraint: the multiplier of each nonnegativity constraint is the partial
derivative less `t`. So the support certificate `SimplexQuadratic.forall_le_iff_exists` is the KKT
condition.

## Main definitions

* `SimplexQuadratic.program`: the problem as a constrained program, in maximization form.

## Main statements

* `SimplexQuadratic.mem_solutions_program_iff`: its solutions are the minimizers over the weights.
* `SimplexQuadratic.isKKTPoint_iff`: the KKT conditions in terms of partial derivatives.
* `SimplexQuadratic.forall_le_iff_exists_isKKTPoint`: weights are optimal iff they are a KKT point
  for some multipliers.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Optimization.SimplexQuadratic

variable {ι : Type*} [Fintype ι]

/-- Minimizing `Q + c` over probability weights, as a constrained program in maximization form. -/
def program (Q : QuadraticMap ℝ (ι → ℝ) ℝ) (c : (ι → ℝ) →ₗ[ℝ] ℝ) :
    ConstrainedProgram (ι → ℝ) ι Unit where
  objective f := -(Q f + c f)
  ineq i f := f i
  eq _ f := ∑ i, f i - 1

variable {Q : QuadraticMap ℝ (ι → ℝ) ℝ} {c : (ι → ℝ) →ₗ[ℝ] ℝ} {w : FinDist ι}

theorem pmf_mem_feasible_program (w : FinDist ι) : w.pmf ∈ (program Q c).feasible :=
  ⟨w.nonneg, fun _ ↦ sub_eq_zero.2 w.sum_one⟩

/-- The solutions of the constrained program are the minimizers over the weights. -/
theorem mem_solutions_program_iff : w.pmf ∈ (program Q c).solutions ↔
    ∀ v : FinDist ι, Q w.pmf + c w.pmf ≤ Q v.pmf + c v.pmf := by
  rw [ConstrainedProgram.mem_solutions_iff]
  constructor
  · intro h v
    exact neg_le_neg_iff.1 (h.2 (pmf_mem_feasible_program v))
  · intro h
    refine ⟨pmf_mem_feasible_program w, fun f hf ↦ ?_⟩
    exact neg_le_neg_iff.2 (h ⟨f, hf.1, sub_eq_zero.1 (hf.2 ())⟩)

omit [Fintype ι] in
/-- A quadratic form has derivative zero at a shifted origin. -/
private theorem hasFDerivAt_quadratic [Finite ι] (Q : QuadraticMap ℝ (ι → ℝ) ℝ) (x : ι → ℝ) :
    HasFDerivAt (fun y ↦ Q (y - x)) (0 : StrongDual ℝ (ι → ℝ)) x := by
  classical
  have := Fintype.ofFinite ι
  have hQ (d : ι → ℝ) : Q d = ∑ i, d i * (Q.polarBilin (Pi.single i 1) d / 2) := by
    have h1 : Q.polarBilin d d = 2 * Q d := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_smul, two_mul]
    have h2 : Q.polarBilin d d = ∑ i, d i * Q.polarBilin (Pi.single i 1) d := by
      conv_lhs => rw [← LinearMap.flip_apply, ← Finset.univ_sum_single d, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.univ_sum_single, LinearMap.flip_apply, ← smul_eq_mul, ← LinearMap.smul_apply,
        ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    simp only [mul_div_assoc', ← Finset.sum_div]
    linarith
  simp only [hQ]
  have hd (i : ι) : DifferentiableAt ℝ
      (fun y ↦ Q.polarBilin (Pi.single i 1) (y - x) / 2) x := by
    have h : Differentiable ℝ fun y ↦
        LinearMap.toContinuousLinearMap (Q.polarBilin (Pi.single i 1)) (y - x) / (2 : ℝ) := by
      fun_prop
    exact h x
  have he (i : ι) : HasFDerivAt (fun y : ι → ℝ ↦ (y - x) i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) x := by
    simpa using (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt.sub_const
      (x i)
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (he i).mul (hd i).hasFDerivAt
  simpa using h

variable [DecidableEq ι]

/-- The Lagrangian at the weights, up to a constant, a linear term in the gaps between the
multipliers and the partial derivatives, and the quadratic form of the step. -/
private theorem lagrangian_eq (lam : ι → ℝ) (mu : Unit → ℝ) (f : ι → ℝ) :
    (program Q c).lagrangian lam mu f =
      (-(Q w.pmf + c w.pmf) + Q.slope c w.pmf w.pmf - mu ()) +
        ∑ i, (lam i - (partialDeriv Q c w i - mu ())) * f i - Q (f - w.pmf) := by
  have hs : Q.slope c w.pmf f = ∑ i, partialDeriv Q c w i * f i := by
    conv_lhs => rw [← Finset.univ_sum_single f, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partialDeriv, mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  have h1 := Q.add_sub_add_eq c w.pmf f
  rw [map_sub, hs] at h1
  simp only [ConstrainedProgram.lagrangian, program, Finset.univ_unique, Finset.sum_singleton,
    PUnit.default_eq_unit, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-- **The KKT conditions.** The multiplier of each nonnegativity constraint is the partial
derivative less the multiplier of the adding-up constraint. It is nonnegative, and zero for every
positive weight. -/
theorem isKKTPoint_iff {lam : ι → ℝ} {mu : Unit → ℝ} :
    (program Q c).IsKKTPoint lam mu w.pmf ↔
      ∀ i, lam i = partialDeriv Q c w i - mu () ∧ 0 ≤ lam i ∧ lam i * w.pmf i = 0 := by
  have hd : HasFDerivAt ((program Q c).lagrangian lam mu)
      (∑ i, (lam i - (partialDeriv Q c w i - mu ())) •
        (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) w.pmf := by
    rw [funext (lagrangian_eq (Q := Q) (c := c) (w := w) lam mu)]
    have h := ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt
        (x := w.pmf)).const_mul (lam i - (partialDeriv Q c w i - mu ()))).const_add
          (-(Q w.pmf + c w.pmf) + Q.slope c w.pmf w.pmf - mu ())).sub
      (hasFDerivAt_quadratic Q w.pmf)
    rw [sub_zero] at h
    exact h
  constructor
  · intro h i
    refine ⟨?_, h.nonneg i, h.complementary i⟩
    have h0 := congrArg (fun L : (ι → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) (hd.unique h.stationary)
    simpa [Pi.single_apply, sub_eq_zero] using h0
  · intro h
    refine ⟨pmf_mem_feasible_program w, ?_, fun i ↦ (h i).2.1, fun i ↦ (h i).2.2⟩
    convert hd using 1
    exact (Finset.sum_eq_zero fun i _ ↦ by rw [(h i).1, sub_self, zero_smul]).symm

omit [DecidableEq ι] in
/-- Weights are optimal iff they are a KKT point for some multipliers. -/
theorem forall_le_iff_exists_isKKTPoint (hQ : ∀ v : FinDist ι, 0 ≤ Q (v.pmf - w.pmf)) :
    (∀ v : FinDist ι, Q w.pmf + c w.pmf ≤ Q v.pmf + c v.pmf) ↔
      ∃ lam mu, (program Q c).IsKKTPoint lam mu w.pmf := by
  classical
  rw [forall_le_iff_exists hQ]
  simp only [isKKTPoint_iff]
  constructor
  · rintro ⟨t, h⟩
    refine ⟨fun i ↦ partialDeriv Q c w i - t, fun _ ↦ t, fun i ↦
      ⟨rfl, sub_nonneg.2 (h i).1, ?_⟩⟩
    rcases (w.nonneg i).eq_or_lt with h0 | h0
    · exact mul_eq_zero_of_right _ h0.symm
    · exact mul_eq_zero_of_left (sub_eq_zero.2 ((h i).2 h0)) _
  · rintro ⟨lam, mu, h⟩
    refine ⟨mu (), fun i ↦ ⟨?_, fun hi ↦ ?_⟩⟩
    · linarith [(h i).1, (h i).2.1]
    · linarith [(h i).1, (mul_eq_zero.1 (h i).2.2).resolve_right hi.ne']

end MathEconLib.Optimization.SimplexQuadratic
