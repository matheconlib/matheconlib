/-
Copyright (c) 2027 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

public import MathEconLib.Statistics.LinearRegression
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Profiling free linear coefficients out of a constrained or penalized fit

Consider minimizing `‖f b - C a‖² + g b` jointly over `b ∈ K` and a free coefficient vector `a`.
The control coefficients can be profiled out. The joint problem is solved exactly when `a` is a
least-squares coefficient of `f b` on the controls `C`, and `b` minimizes `‖M (f b)‖² + g b` over
`K`, where `M` is the residual maker of `C`.

With `f b = y - X b`, no penalty, and no constraint, this is the Frisch–Waugh–Lovell theorem in
`MathEconLib.Statistics.LinearRegression`. The constraint set, the penalty, and the dependence of
the residual on `b` are arbitrary here, so the same step removes an unpenalized intercept or a set
of fixed effects from ridge regression, from weights restricted to a simplex, and from nonlinear
least squares.

## Main statements

* `LinearRegression.norm_sub_sq_eq`: the squared residual splits into its residualized part and
  the distance from the best control fit.
* `LinearRegression.isMinOn_profile_iff`: joint minimization is profiled minimization together with
  the normal equations for the controls.
-/

@[expose] public section

open Submodule

namespace MathEconLib.Statistics.LinearRegression

variable {A B E : Type*} [AddCommGroup A] [Module ℝ A] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (C : A →ₗ[ℝ] E) [C.range.HasOrthogonalProjection]

/-- For any control coefficients, the squared residual is the squared norm of the residualized
vector plus the squared distance between the best control fit and the one used. -/
theorem norm_sub_sq_eq (v : E) (a : A) :
    ‖v - C a‖ ^ 2 = ‖residualMaker C v‖ ^ 2 + ‖C.range.starProjection v - C a‖ ^ 2 := by
  have hM : residualMaker C v = v - C.range.starProjection v :=
    starProjection_orthogonal_val (K := C.range) v
  have h : v - C a = residualMaker C v + (C.range.starProjection v - C a) := by rw [hM]; abel
  have ho : inner ℝ (residualMaker C v) (C.range.starProjection v - C a) = 0 := by
    rw [hM]
    exact inner_left_of_mem_orthogonal
      (sub_mem (starProjection_apply_mem _ _) (C.mem_range_self a))
      (sub_starProjection_mem_orthogonal v)
  rw [h, norm_add_sq_real, ho, mul_zero, add_zero]

/-- **Profiling.** A pair minimizes a constrained, penalized least-squares criterion with free
linear controls iff the control coefficients solve their normal equations and the remaining
argument minimizes the criterion after residualizing. -/
theorem isMinOn_profile_iff (f : B → E) (g : B → ℝ) {K : Set B} {a : A} {b : B} (hb : b ∈ K) :
    IsMinOn (fun p : A × B ↦ ‖f p.2 - C p.1‖ ^ 2 + g p.2) (Set.univ ×ˢ K) (a, b) ↔
      IsLeastSquaresCoeff C (f b) a ∧
        IsMinOn (fun b ↦ ‖residualMaker C (f b)‖ ^ 2 + g b) K b := by
  have hfit (b' : B) : ∃ a', C a' = C.range.starProjection (f b') :=
    starProjection_apply_mem C.range (f b')
  rw [isMinOn_iff, isMinOn_iff, isLeastSquaresCoeff_iff_fitted_eq_starProjection]
  constructor
  · intro h
    have ha : C a = C.range.starProjection (f b) := by
      obtain ⟨a', ha'⟩ := hfit b
      have := h (a', b) ⟨trivial, hb⟩
      dsimp only at this
      rw [norm_sub_sq_eq C _ a, norm_sub_sq_eq C _ a', ha', sub_self, norm_zero] at this
      have hz : ‖C.range.starProjection (f b) - C a‖ ^ 2 = 0 :=
        le_antisymm (by linarith) (sq_nonneg _)
      exact (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hz))).symm
    refine ⟨ha, fun b' hb' ↦ ?_⟩
    obtain ⟨a', ha'⟩ := hfit b'
    have := h (a', b') ⟨trivial, hb'⟩
    dsimp only at this
    rw [norm_sub_sq_eq C _ a, norm_sub_sq_eq C _ a', ha, ha', sub_self, sub_self, norm_zero] at this
    linarith
  · rintro ⟨ha, h⟩ ⟨a', b'⟩ ⟨-, hb'⟩
    have := h b' hb'
    dsimp only
    rw [norm_sub_sq_eq C _ a, norm_sub_sq_eq C _ a', ha, sub_self, norm_zero]
    linarith [sq_nonneg ‖C.range.starProjection (f b') - C a'‖]

end MathEconLib.Statistics.LinearRegression
