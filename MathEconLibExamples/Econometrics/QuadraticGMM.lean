/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# Differentiating a fixed-weight GMM criterion

At each evaluation point one can differentiate a linear combination of residuals
with coefficients evaluated at that point. These coefficients must be recomputed
when the parameters move. The matrix may weight different blocks jointly.
If the matrix itself varies along the path, its derivative requires another term.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.QuadraticGMM

open Matrix

variable {K : Type*} [Fintype K]

/-- The derivative of a fixed quadratic form uses its symmetrized cotangent.
No block structure, symmetry, or definiteness restriction is needed. -/
theorem hasDerivAt_quadratic (W : Matrix K K ℝ) (m : K → ℝ → ℝ)
    (dm : K → ℝ) (t : ℝ) (hm : ∀ k, HasDerivAt (m k) (dm k) t) :
    HasDerivAt (fun x => ((fun k => m k x) ⬝ᵥ (W *ᵥ (fun k => m k x))) / 2)
      (∑ k, (((W + Wᵀ) *ᵥ (fun j => m j t)) k / 2) * dm k) t := by
  have h := (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) =>
    (hm k).mul (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
      (hm j).const_mul (W k j))).div_const 2
  have hraw : HasDerivAt
      (fun x => ((fun k => m k x) ⬝ᵥ (W *ᵥ (fun k => m k x))) / 2)
      ((dm ⬝ᵥ (W *ᵥ (fun k => m k t)) +
        (fun k => m k t) ⬝ᵥ (W *ᵥ dm)) / 2) t := by
    convert h using 1 <;> simp only [dotProduct, mulVec, Finset.sum_add_distrib, Pi.mul_apply]
  convert hraw using 1
  rw [dotProduct_mulVec (fun k => m k t) W dm, ← mulVec_transpose, dotProduct_comm dm,
    ← add_dotProduct, ← add_mulVec]
  simp only [dotProduct, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Transfer the derivative of the scalarization frozen at `t` to the
quadratic GMM objective. The weight matrix can contain cross-moment weights. -/
theorem hasDerivAt_quadratic_of_scalarization (W : Matrix K K ℝ)
    (m : K → ℝ → ℝ) (t dq : ℝ)
    (hm : ∀ k, DifferentiableAt ℝ (m k) t)
    (hs : HasDerivAt (fun x => ∑ k,
      (((W + Wᵀ) *ᵥ (fun j => m j t)) k / 2) * m k x) dq t) :
    HasDerivAt (fun x => ((fun k => m k x) ⬝ᵥ (W *ᵥ (fun k => m k x))) / 2)
      dq t := by
  have hd := fun k => (hm k).hasDerivAt
  have h := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) =>
    (hd k).const_mul ((((W + Wᵀ) *ᵥ (fun j => m j t)) k) / 2)
  rw [← h.unique hs]
  exact hasDerivAt_quadratic W m _ t hd

end MathEconLib.Examples.Econometrics.QuadraticGMM
