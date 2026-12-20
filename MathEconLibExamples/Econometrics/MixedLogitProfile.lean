/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Linear IV profiling and finite feature lifts

For a fixed symmetric positive semidefinite moment weight, normal equations give a global
linear-IV minimum and an exact nonnegative objective gap. A target affine in any finite
family of features has an affine coefficient profile and a quadratic profiled criterion.
The features may themselves be polynomial or nonlinear functions of structural parameters.

The abstract moment space represents `y = Z'δ/n` and `A = Z'X/n`; its bilinear form is
`B u v = u'Wv`. Normal equations and positive semidefiniteness are explicit hypotheses.
`normal_of_rightInverse` derives the former from an adjoint representation and a right
inverse of the normal operator. No invertibility or rank assumption is hidden in a definition.
A free feature optimum transfers to the structural problem when its features are
attained by a feasible structural parameter. Under uniqueness of the free optimum, this
condition is also necessary for attaining the same value. These results concern the sample
criterion.

## References

Bernard Salanié and Frank A. Wolak (2022), *Fast, Detail-free, and Approximately Correct:
Estimating Mixed Demand Systems* (FRAC),
[Appendix B.1](https://bsalanie.github.io/files/FRAC_17June2022.pdf), develops higher-order
expansions and artificial regressors for mixed binary choice. The results here provide
separate abstract linear algebra for profiling and feature restrictions; they do not
formalize those expansions or their approximation error.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.MixedLogitProfile

open scoped BigOperators

variable {E V : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup V] [Module ℝ V]

/-- The weighted squared moment residual. -/
def criterion (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (A : V →ₗ[ℝ] E) (y : E) (β : V) : ℝ :=
  B (y - A β) (y - A β)

/-- Subtract the fitted moment component from a target. -/
def residual (A : V →ₗ[ℝ] E) (H : E →ₗ[ℝ] V) : E →ₗ[ℝ] E :=
  LinearMap.id - A.comp H

/-- A right inverse of the normal operator supplies the normal equations.
`L` represents the weighted adjoint through the pairing `D` on coefficient space. -/
theorem normal_of_rightInverse
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (D : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (A : V →ₗ[ℝ] E) (L : E →ₗ[ℝ] V) (G : V →ₗ[ℝ] V)
    (hrep : ∀ v y, B (A v) y = D v (L y))
    (hinv : ∀ v, L (A (G v)) = v) :
    ∀ y v, B (A v) (y - A ((G.comp L) y)) = 0 := by
  intro y v
  rw [hrep, map_sub]
  simp only [LinearMap.comp_apply, hinv, sub_self, map_zero]

/-- Exact objective gap around the normal-equation solution. -/
theorem criterion_gap
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (A : V →ₗ[ℝ] E) (H : E →ₗ[ℝ] V)
    (hsym : ∀ u v, B u v = B v u)
    (hnormal : ∀ y v, B (A v) (y - A (H y)) = 0) (y : E) (β : V) :
    criterion B A y β = criterion B A y (H y) + B (A (β - H y)) (A (β - H y)) := by
  have hres : y - A β = (y - A (H y)) - A (β - H y) := by
    rw [map_sub]
    module
  have hcross := hnormal y (β - H y)
  have hcross' : B (y - A (H y)) (A (β - H y)) = 0 := by
    rw [hsym]
    exact hcross
  have hexpand (u v : E) : B (u - v) (u - v) =
      B u u - B u v - B v u + B v v := by
    simp only [map_sub, LinearMap.sub_apply]
    ring
  unfold criterion
  rw [hres, hexpand, hcross, hcross']
  ring

/-- Positive semidefiniteness suffices for global minimization; uniqueness is not required. -/
theorem profile_minimizes
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (A : V →ₗ[ℝ] E) (H : E →ₗ[ℝ] V)
    (hsym : ∀ u v, B u v = B v u) (hpsd : ∀ u, 0 ≤ B u u)
    (hnormal : ∀ y v, B (A v) (y - A (H y)) = 0) (y : E) (β : V) :
    criterion B A y (H y) ≤ criterion B A y β := by
  rw [criterion_gap B A H hsym hnormal y β]
  exact le_add_of_nonneg_right (hpsd _)

variable {I : Type*} [Fintype I]

/-- A target affine in an arbitrary finite feature vector. -/
def target (y₀ : E) (Y : I → E) (z : I → ℝ) : E := y₀ + ∑ i, z i • Y i

/-- Profiling is affine in the same features, with precomputable coefficients. -/
theorem profile_affine (H : E →ₗ[ℝ] V) (y₀ : E) (Y : I → E) (z : I → ℝ) :
    H (target y₀ Y z) = H y₀ + ∑ i, z i • H (Y i) := by
  simp [target, map_sum]

/-- The profiled criterion is a quadratic polynomial in the lifted features.
Polynomial structural features therefore yield a polynomial structural criterion. -/
theorem profile_quadratic
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (A : V →ₗ[ℝ] E) (H : E →ₗ[ℝ] V)
    (hsym : ∀ u v, B u v = B v u) (y₀ : E) (Y : I → E) (z : I → ℝ) :
    let R := residual A H
    criterion B A (target y₀ Y z) (H (target y₀ Y z)) =
      B (R y₀) (R y₀) + 2 * (∑ i, z i * B (R y₀) (R (Y i))) +
        ∑ i, ∑ j, z i * z j * B (R (Y i)) (R (Y j)) := by
  let R := residual A H
  change B (R (target y₀ Y z)) (R (target y₀ Y z)) = _
  have hexpand (u v : E) : B (u + v) (u + v) =
      B u u + 2 * B u v + B v v := by
    simp only [map_add, LinearMap.add_apply]
    rw [hsym v u]
    ring
  rw [profile_affine R, hexpand]
  have hcross : B (R y₀) (∑ i, z i • R (Y i)) =
      ∑ i, z i * B (R y₀) (R (Y i)) := by
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [hcross]
  congr 1
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hsym (R (Y j)) (R (Y i))]
  ring

/-- The explicit quadratic is the attained minimum over all linear coefficients. -/
theorem quadratic_is_minimum
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (A : V →ₗ[ℝ] E) (H : E →ₗ[ℝ] V)
    (hsym : ∀ u v, B u v = B v u) (hpsd : ∀ u, 0 ≤ B u u)
    (hnormal : ∀ y v, B (A v) (y - A (H y)) = 0)
    (y₀ : E) (Y : I → E) (z : I → ℝ) :
    let R := residual A H
    let q := B (R y₀) (R y₀) + 2 * (∑ i, z i * B (R y₀) (R (Y i))) +
      ∑ i, ∑ j, z i * z j * B (R (Y i)) (R (Y j))
    (∃ β, criterion B A (target y₀ Y z) β = q) ∧
      ∀ β, q ≤ criterion B A (target y₀ Y z) β := by
  dsimp only
  rw [← profile_quadratic B A H hsym y₀ Y z]
  exact ⟨⟨H (target y₀ Y z), rfl⟩, profile_minimizes B A H hsym hpsd hnormal _⟩

/-- A free feature optimum is a structural optimum whenever it obeys the feature
restrictions at a feasible structural parameter. Together with profiling this certifies
global optimality jointly over structural parameters and unrestricted linear coefficients. -/
theorem structural_of_free_optimum {Θ : Type*}
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (A : V →ₗ[ℝ] E) (H : E →ₗ[ℝ] V)
    (hsym : ∀ u v, B u v = B v u) (hpsd : ∀ u, 0 ≤ B u u)
    (hnormal : ∀ y v, B (A v) (y - A (H y)) = 0)
    (y₀ : E) (Y : I → E) (φ : Θ → I → ℝ) (feasible : Set Θ)
    (zstar : I → ℝ) (θstar : Θ) (hfeas : θstar ∈ feasible)
    (hfeature : φ θstar = zstar)
    (hfree : ∀ z, criterion B A (target y₀ Y zstar) (H (target y₀ Y zstar)) ≤
      criterion B A (target y₀ Y z) (H (target y₀ Y z))) :
    θstar ∈ feasible ∧ ∀ θ ∈ feasible, ∀ β,
      criterion B A (target y₀ Y (φ θstar)) (H (target y₀ Y (φ θstar))) ≤
        criterion B A (target y₀ Y (φ θ)) β := by
  refine ⟨hfeas, ?_⟩
  intro θ _ β
  rw [hfeature]
  exact (hfree (φ θ)).trans (profile_minimizes B A H hsym hpsd hnormal _ β)

/-- With a unique free optimum, an unrestricted IV fit can satisfy the structural
restrictions without loss exactly when its feature vector is structurally attainable.
Uniqueness is an explicit hypothesis, independent of any rank condition. -/
theorem structural_attainment_iff {Θ : Type*}
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (A : V →ₗ[ℝ] E) (H : E →ₗ[ℝ] V)
    (hsym : ∀ u v, B u v = B v u) (hpsd : ∀ u, 0 ≤ B u u)
    (hnormal : ∀ y v, B (A v) (y - A (H y)) = 0)
    (y₀ : E) (Y : I → E) (φ : Θ → I → ℝ) (feasible : Set Θ) (zstar : I → ℝ)
    (hfree : ∀ z, criterion B A (target y₀ Y zstar) (H (target y₀ Y zstar)) ≤
      criterion B A (target y₀ Y z) (H (target y₀ Y z)))
    (hunique : ∀ z,
      criterion B A (target y₀ Y z) (H (target y₀ Y z)) =
        criterion B A (target y₀ Y zstar) (H (target y₀ Y zstar)) → z = zstar) :
    (∃ θ ∈ feasible, ∃ β,
      criterion B A (target y₀ Y (φ θ)) β =
        criterion B A (target y₀ Y zstar) (H (target y₀ Y zstar))) ↔
      ∃ θ ∈ feasible, φ θ = zstar := by
  constructor
  · rintro ⟨θ, hθ, β, hvalue⟩
    refine ⟨θ, hθ, hunique (φ θ) ?_⟩
    apply le_antisymm _ (hfree (φ θ))
    calc
      criterion B A (target y₀ Y (φ θ)) (H (target y₀ Y (φ θ))) ≤
          criterion B A (target y₀ Y (φ θ)) β :=
        profile_minimizes B A H hsym hpsd hnormal _ β
      _ = criterion B A (target y₀ Y zstar) (H (target y₀ Y zstar)) := hvalue
  · rintro ⟨θ, hθ, hfeature⟩
    refine ⟨θ, hθ, H (target y₀ Y zstar), ?_⟩
    rw [hfeature]

end MathEconLib.Examples.Econometrics.MixedLogitProfile
