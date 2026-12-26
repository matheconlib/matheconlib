/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-!
# Exact-real identities for finite automobile demand calculations

Row scaling preserves finite mixed-logit shares with an outside option at utility zero.
The real identity permits signed or unnormalized weights.
For differentiable whitened moments and coefficient paths, pointwise normal equations
cancel the coefficient derivative from the squared-residual derivative. The design and
moment weight are fixed along the path. Existence of a differentiable coefficient
selection is a premise of the application.

The curvature identity reuses the same rows for the demand and pricing systems.
`coupled_adjoint` proves the scalar contraction once the two linearizations and the
two adjoint solves are supplied. Deriving the system from a differentiable model
and checking the numerical solves remain separate tasks.

These identities support computations in the automobile-demand setting of Berry,
Levinsohn, and Pakes (1995). The companion linked from
`docs/automobile-blp/README.md`
tests floating-point accuracy and execution speed separately. See
`docs/automobile-blp/Mathematics.md` for the derivation, including the sign of
the cost response. The five exact examples in
`MathEconLibTest/Econometrics/MixedLogitAutomobile.lean` exercise these identities
and the separate constant-cost exclusion theorem.

The variable projection and adjoint arguments below specialize standard methods
to fixed design and a pair of linearized systems. They leave out the general
pseudoinverse derivative and the construction of a differentiable solution path.

## References

Steven Berry, James Levinsohn, and Ariel Pakes (1995), *Automobile Prices in Market
Equilibrium*, Econometrica 63(4), 841–890.
[DOI: 10.2307/2171802](https://doi.org/10.2307/2171802).

Gene H. Golub and Victor Pereyra (1973), *The Differentiation of Pseudo-Inverses and
Nonlinear Least Squares Problems Whose Variables Separate*, SIAM Journal on
Numerical Analysis 10, 413–432. [DOI: 10.1137/0710036](https://doi.org/10.1137/0710036).

Michael B. Giles and Niles A. Pierce (2000), *An Introduction to the Adjoint Approach
to Design*, Flow, Turbulence and Combustion 65, 393–415.
[Authors' publication list](https://people.maths.ox.ac.uk/gilesm/old/adjoint.html).
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.MixedLogitAutomobile

open scoped BigOperators

variable {I J : Type*} [Fintype J]

/-- The outside option after the common row scaling. -/
noncomputable def outsideFactor (b : I → ℝ) (i : I) : ℝ := Real.exp (-b i)

/-- Draw-specific inside factors at the reference utilities. -/
noncomputable def factor (c : J → ℝ) (v : I → J → ℝ) (b : I → ℝ)
    (i : I) (j : J) : ℝ := Real.exp (c j + v i j - b i)

/-- Common utility coordinates relative to the reference. -/
noncomputable def coordinate (d c : J → ℝ) (j : J) : ℝ := Real.exp (d j - c j)

/-- Unscaled denominator, including the outside option at utility zero. -/
noncomputable def denominator (d : J → ℝ) (v : I → J → ℝ) (i : I) : ℝ :=
  1 + ∑ j, Real.exp (d j + v i j)

/-- The denominator with the outside option scaled with the inside options. -/
noncomputable def scaledDenominator (d c : J → ℝ) (v : I → J → ℝ)
    (b : I → ℝ) (i : I) : ℝ :=
  outsideFactor b i + ∑ j, factor c v b i j * coordinate d c j

/-- Factorized finite weighted share at arbitrary real row shifts. -/
noncomputable def share [Fintype I] (d c : J → ℝ) (v : I → J → ℝ)
    (b w : I → ℝ) (j : J) : ℝ :=
  coordinate d c j * ∑ i, factor c v b i j * (w i / scaledDenominator d c v b i)

omit [Fintype J] in
/-- Factorized coordinates equal a common row scale times unscaled attractions. -/
lemma factor_coordinate (d c : J → ℝ) (v : I → J → ℝ)
    (b : I → ℝ) (i : I) (j : J) :
    factor c v b i j * coordinate d c j =
      outsideFactor b i * Real.exp (d j + v i j) := by
  unfold factor coordinate outsideFactor
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- The entire denominator is multiplied by the same positive row factor. -/
lemma scaledDenominator_eq (d c : J → ℝ) (v : I → J → ℝ)
    (b : I → ℝ) (i : I) :
    scaledDenominator d c v b i = outsideFactor b i * denominator d v i := by
  unfold scaledDenominator denominator
  simp_rw [factor_coordinate]
  rw [mul_add, mul_one, Finset.mul_sum]

/-- Each row has the same inside probabilities after arbitrary real scaling. -/
theorem row_inside_eq (d c : J → ℝ) (v : I → J → ℝ)
    (b : I → ℝ) (i : I) (j : J) :
    factor c v b i j * coordinate d c j / scaledDenominator d c v b i =
      Real.exp (d j + v i j) / denominator d v i := by
  rw [factor_coordinate, scaledDenominator_eq]
  exact mul_div_mul_left _ _ (Real.exp_ne_zero _)

variable [Fintype I]

/-- Terminal factorized share identity, including non-normalized or signed weights. -/
theorem share_eq_mixedLogit (d c : J → ℝ) (v : I → J → ℝ)
    (b w : I → ℝ) (j : J) :
    share d c v b w j =
      ∑ i, w i * Real.exp (d j + v i j) /
        (1 + ∑ k, Real.exp (d k + v i k)) := by
  unfold share
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = w i * (factor c v b i j * coordinate d c j /
        scaledDenominator d c v b i) := by ring
    _ = _ := by rw [row_inside_eq]; unfold denominator; ring

omit [Fintype J] in
/-- Evaluate a weighted logit Jacobian as a diagonal minus a Gram matrix.
For demand take `a i = w i`. Within a firm's block take the integration weight
times the draw's positive price sensitivity. The probabilities can be supplied by
`row_inside_eq`. This is an entry identity, independent of the linear solver. -/
theorem curvature_eq_diagonal_sub_gram [DecidableEq J] (q : I → J → ℝ)
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (j k : J) :
    (∑ i, a i * q i j * ((if j = k then 1 else 0) - q i k)) =
      (∑ i, a i * q i j) * (if j = k then 1 else 0) -
        ∑ i, (Real.sqrt (a i) * q i j) * (Real.sqrt (a i) * q i k) := by
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_sub, mul_mul_mul_comm (Real.sqrt (a i)) (q i j), Real.mul_self_sqrt (ha i),
    mul_assoc (a i) (q i j) (q i k)]

open Matrix in
/-- The directional derivative of a scalar objective can use two adjoints.
The linearized share equation has direct forcing `b`. In the linearized pricing
equation, `B` maps changes in utilities into the right side, and `e` is the direct
parameter contribution. The two transpose solves depend on the objective partials
`gδ` and `gc`, independently of the direction. Each equation is a premise, so no
assumption of invertibility or differentiability is needed for the algebra. -/
theorem coupled_adjoint (A M B : Matrix J J ℝ) (dδ dc b e gδ gc lam z : J → ℝ)
    (hdemand : A *ᵥ dδ = -b)
    (hsupply : M *ᵥ dc = B *ᵥ dδ + e)
    (hcost : Mᵀ *ᵥ lam = gc)
    (hutility : Aᵀ *ᵥ z = gδ + Bᵀ *ᵥ lam) :
    gδ ⬝ᵥ dδ + gc ⬝ᵥ dc = lam ⬝ᵥ e - z ⬝ᵥ b := by
  have h : gδ ⬝ᵥ dδ + lam ⬝ᵥ (B *ᵥ dδ) = -(z ⬝ᵥ b) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ← add_dotProduct, ← hutility,
      mulVec_transpose, ← dotProduct_mulVec, hdemand, dotProduct_neg]
  rw [← hcost, mulVec_transpose, ← dotProduct_mulVec, hsupply, dotProduct_add,
    ← add_assoc, h, add_comm, sub_eq_add_neg]

variable {M K : Type*} [Fintype M] [Fintype K]

/-- At the IV normal equations, derivatives of the fitted linear coefficients
cancel from the directional derivative of the squared residual norm. -/
theorem profile_pairing (A : M → K → ℝ) (r dy : M → ℝ) (db : K → ℝ)
    (normal : ∀ k, (∑ m, r m * A m k) = 0) :
    (∑ m, r m * (dy m - ∑ k, A m k * db k)) = ∑ m, r m * dy m := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm (f := fun m k => r m * A m k * db k)]
  simp_rw [← Finset.sum_mul, normal]
  simp

/-- The profiled objective derivative along a differentiable path.
A normal equation at the evaluation point suffices. No rank assumption
or assertion of existence of a differentiable selection is needed here. -/
theorem profile_derivative (A : M → K → ℝ) (y : M → ℝ → ℝ) (b : K → ℝ → ℝ)
    (dy : M → ℝ) (db : K → ℝ) (x : ℝ)
    (hy : ∀ m, HasDerivAt (y m) (dy m) x)
    (hb : ∀ k, HasDerivAt (b k) (db k) x)
    (normal : ∀ k, (∑ m, (y m x - ∑ l, A m l * b l x) * A m k) = 0) :
    HasDerivAt (fun t => ∑ m, (y m t - ∑ k, A m k * b k t) ^ 2)
      (2 * ∑ m, (y m x - ∑ k, A m k * b k x) * dy m) x := by
  rw [← profile_pairing A _ dy db normal, Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro m _
  have h : HasDerivAt (fun t => ∑ k, A m k * b k t) (∑ k, A m k * db k) x :=
    HasDerivAt.fun_sum fun k _ => (hb k).const_mul (A m k)
  convert! ((hy m).sub h).pow 2 using 1
  simp [mul_assoc]

end MathEconLib.Examples.Econometrics.MixedLogitAutomobile
