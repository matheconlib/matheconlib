/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Statistics.LeastSquaresNewton
public import MathEconLibExamples.Econometrics.AdaptiveGMM
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact weighted quadratic step and its nonlinear boundary

The weighted affine residual is 2(x−3). The native GMM directional
score is 4(x−3) and its Hessian is 4. The correction 3−x solves the
native least-squares increment equation from every starting coefficient.
The nonlinear residual x² instead has score 2 and curvature 6 at x=1;
its Newton update 2/3 is not a minimizer.
-/

@[expose] public noncomputable section

open MathEconLib.Statistics.LinearRegression
open MathEconLib.Examples.Econometrics.AdaptiveGMM
open scoped InnerProductSpace

namespace MathEconLibTest.LeastSquaresNewton

/-- Fixed stage map: weighting by two. -/
def weightedDesign : ℝ →ₗ[ℝ] ℝ := 2 • LinearMap.id

/-- The correction solves the actual native normal-increment equation. -/
theorem weighted_increment (b : ℝ) :
    IsNewtonIncrement weightedDesign 6 b (3 - b) := by
  intro v
  have he : weightedDesign (3 - b) = 6 - weightedDesign b := by
    simp [weightedDesign]; ring
  rw [he]

/-- This is a true one-step global certificate regardless of initialization. -/
theorem weighted_optimal (b c : ℝ) :
    halfSquaredLoss weightedDesign 6 (b + (3 - b)) ≤
      halfSquaredLoss weightedDesign 6 c :=
  one_step_optimal weightedDesign 6 b (3 - b) (weighted_increment b) c

/-- Actual first derivative from Mustafa's stage-score API. -/
theorem affine_score (t : ℝ) :
    HasDerivAt (fun x : ℝ => (2 * (x - 3)) ^ 2 / 2) (4 * (t - 3)) t := by
  have h := score (fun (_ : Unit) (_ : Unit) => (2 : ℝ))
    (fun _ x => x - 3) (fun _ => 1) t
    (fun _ => (hasDerivAt_id' t).sub_const 3)
  have hh : HasDerivAt (fun x : ℝ => (2 * (x - 3)) ^ 2 / 2)
      (2 * (t - 3) * 2) t := by simpa using h
  convert hh using 1
  ring

/-- The exact second derivative from Mustafa's existing curvature theorem. -/
theorem affine_curvature (t : ℝ) :
    HasDerivAt (deriv fun x : ℝ => (2 * (x - 3)) ^ 2 / 2) 4 t := by
  have hr (x : ℝ) : HasDerivAt (fun z : ℝ => 2 * (z - 3)) 2 x := by
    simpa using ((hasDerivAt_id' x).sub_const 3).const_mul 2
  have h := objective_curvature (fun (_ : Unit) x => 2 * (x - 3))
    (fun _ _ => 2) (fun _ => 0) t
    (fun _ => Filter.Eventually.of_forall hr) (fun _ => hasDerivAt_const t (2 : ℝ))
  convert h using 1 <;> norm_num

/-- A numerical Newton step using the exact derivative and Hessian lands at
the same coefficient as the independent native certificate. -/
theorem affine_one_step (t : ℝ) :
    t - (4 * (t - 3)) / 4 = 3 ∧
    IsNewtonIncrement weightedDesign 6 t (-(4 * (t - 3)) / 4) := by
  constructor
  · ring
  · convert weighted_increment t using 1; ring

/-- Rank deficiency: every correction solves the zero-design normal equation.
The optimal residual is nonzero, although the excess objective vanishes. -/
theorem singular_boundary :
    (∀ b d : ℝ, IsNewtonIncrement (0 : ℝ →ₗ[ℝ] ℝ) 1 b d) ∧
    (∀ b : ℝ, halfSquaredLoss (0 : ℝ →ₗ[ℝ] ℝ) 1 b = 1 / 2) := by
  constructor
  · intro b d v
    simp
  · intro b
    norm_num [halfSquaredLoss]

/-- Nonlinear residual score: actual derivative at 1 equals 2. -/
theorem nonlinear_score :
    HasDerivAt (fun x : ℝ => (x ^ 2) ^ 2 / 2) 2 1 := by
  have hr : HasDerivAt (fun x : ℝ => x ^ 2) 2 1 := by
    convert (hasDerivAt_id' (1 : ℝ)).fun_pow 2 using 1; norm_num
  have h := score (fun (_ : Unit) (_ : Unit) => (1 : ℝ))
    (fun _ x => x ^ 2) (fun _ => 2) 1 (fun _ => hr)
  convert h using 1 <;> norm_num

/-- Nonlinear residual curvature includes the exact residual-curvature term. -/
theorem nonlinear_curvature :
    HasDerivAt (deriv fun x : ℝ => (x ^ 2) ^ 2 / 2) 6 1 := by
  have hr (x : ℝ) : HasDerivAt (fun z : ℝ => z ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_id' x).fun_pow 2
  have hv : HasDerivAt (fun x : ℝ => 2 * x) 2 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).const_mul 2
  have h := objective_curvature (fun (_ : Unit) x => x ^ 2)
    (fun _ x => 2 * x) (fun _ => 2) 1
    (fun _ => Filter.Eventually.of_forall hr) (fun _ => hv)
  convert h using 1 <;> norm_num

/-- Despite strictly positive Hessian at the initial point, one exact Newton
step on this nonlinear objective has strictly positive loss, unlike x=0. -/
theorem nonlinear_one_step_not_optimal :
    (1 : ℝ) - 2 / 6 = 2 / 3 ∧
    ((0 : ℝ) ^ 2) ^ 2 / 2 < (((1 : ℝ) - 2 / 6) ^ 2) ^ 2 / 2 := by
  norm_num

end MathEconLibTest.LeastSquaresNewton
