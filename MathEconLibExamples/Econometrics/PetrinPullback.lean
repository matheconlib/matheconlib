/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.PetrinSurveyAdjoint
import Mathlib.Tactic.Ring

/-!
# Adjoints for the survey and pricing gradient

The finite-block identities in this module support the Rust companion linked from
`docs/petrin/README.md`. The product set is one firm’s block for pricing
and the entire inside menu for the demand derivative. The application assumes
exact share matching and exact adjoint solves along a differentiable path.

The application follows the [PyBLP finite-draw specification](https://pyblp.readthedocs.io/en/stable/_notebooks/tutorial/petrin.html)
inspired by Amil Petrin (2002), [Quantifying the Benefits of New Products: The Case of the Minivan](https://doi.org/10.1086/340779),
*Journal of Political Economy* 110(4), 705–729. The results here cover the
calculus for that specification. Welfare counterfactuals are outside the scope.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.PetrinPullback
open scoped BigOperators
variable {J : Type*} [Fintype J]

/-- The ownership-block contraction before differentiation. -/
theorem block_value [DecidableEq J] (p l e : J → ℝ) (a : ℝ) :
    (∑ j, ∑ k, l j * (a * p j * ((if j = k then 1 else 0) - p k)) * e k) =
      a * ((∑ j, p j * l j * e j) - (∑ j, p j * l j) * (∑ k, p k * e k)) := by
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  have hd : (∑ j, ∑ k, l j * (a * p j * (if j = k then 1 else 0)) * e k) =
      a * ∑ j, p j * l j * e j := by
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hd]
  have hp : (∑ j, ∑ k, l j * (a * p j * p k) * e k) =
      a * (∑ j, p j * l j) * (∑ k, p k * e k) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hp]
  ring

/-- The `direct` and `row` formula in the firm's loop of `State::score`.
All three product-rule terms are retained. -/
theorem block_tangent [DecidableEq J] (p dp l e : J → ℝ) (a da : ℝ) :
    (∑ j, ∑ k, l j *
      (da * p j * ((if j = k then 1 else 0) - p k) +
       a * dp j * ((if j = k then 1 else 0) - p k) - a * p j * dp k) * e k) =
      da * ((∑ j, p j * l j * e j) - (∑ j, p j * l j) * (∑ k, p k * e k)) +
      ∑ j, dp j * a * (l j * (e j - ∑ k, p k * e k) - e j * ∑ k, p k * l k) := by
  have hsplit (j k : J) : l j *
      (da * p j * ((if j = k then 1 else 0) - p k) +
       a * dp j * ((if j = k then 1 else 0) - p k) - a * p j * dp k) * e k =
      l j * (da * p j * ((if j = k then 1 else 0) - p k)) * e k +
      l j * (a * dp j * (if j = k then 1 else 0)) * e k -
      a * (dp j * l j) * (p k * e k) - a * (p j * l j) * (dp k * e k) := by ring
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [block_value]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hprod (x y : J → ℝ) : (∑ j, ∑ k, a * x j * y k) = a * (∑ j, x j) * ∑ k, y k := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hprod, hprod]
  have hrow : (∑ j, dp j * a * (l j * (e j - ∑ k, p k * e k) - e j * ∑ k, p k * l k)) =
      (∑ j, l j * (a * dp j) * e j) -
      a * (∑ j, dp j * l j) * (∑ k, p k * e k) -
      a * (∑ j, dp j * e j) * (∑ k, p k * l k) := by
    calc
      _ = ∑ j, (l j * (a * dp j) * e j - a * (dp j * l j) * (∑ k, p k * e k) -
          a * (dp j * e j) * (∑ k, p k * l k)) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hrow]
  ring

/-- Actual product-rule calculus composed with the reverse contraction. -/
theorem block_derivative [DecidableEq J]
    (p : ℝ → J → ℝ) (a : ℝ → ℝ) (dp l e : J → ℝ) (da t : ℝ)
    (hp : ∀ j, HasDerivAt (fun x => p x j) (dp j) t)
    (ha : HasDerivAt a da t) :
    HasDerivAt (fun x => ∑ j, ∑ k,
      l j * (a x * p x j * ((if j = k then 1 else 0) - p x k)) * e k)
      (da * ((∑ j, p t j * l j * e j) - (∑ j, p t j * l j) * (∑ k, p t k * e k)) +
       ∑ j, dp j * a t * (l j * (e j - ∑ k, p t k * e k) - e j * ∑ k, p t k * l k)) t := by
  rw [← block_tangent]
  apply HasDerivAt.fun_sum
  intro j _
  apply HasDerivAt.fun_sum
  intro k _
  convert ((((ha.mul (hp j)).mul ((hp k).const_sub
    (if j = k then 1 else 0))).const_mul (l j)).mul_const (e k)) using 1
  simp only [Pi.mul_apply]
  ring
/-- Softmax reverse multiplication on the inside menu, allowing an outside
option: no assumption that inside probabilities sum to one is imposed. -/
theorem softmax_pairing (p r v : J → ℝ) :
    (∑ j, r j * (p j * (v j - ∑ k, p k * v k))) =
      ∑ j, p j * (r j - ∑ k, p k * r k) * v j := by
  have hleft : (∑ j, r j * (p j * (v j - ∑ k, p k * v k))) =
      (∑ j, p j * r j * v j) - (∑ j, p j * r j) * (∑ k, p k * v k) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hright : (∑ j, p j * (r j - ∑ k, p k * r k) * v j) =
      (∑ j, p j * r j * v j) - (∑ k, p k * r k) * (∑ j, p j * v j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hleft, hright]

variable {I : Type*} [Fintype I]
/-- Exact adjoint cancellation, with the response and correction arrays exposed.
The zero pairing follows from fixed product shares in the softmax consumer. -/
theorem utility_cancellation (z c v : I → J → ℝ) (d u : J → ℝ)
    (hsolve : ∀ j, ∑ i, c i j = d j + ∑ i, z i j)
    (hzero : (∑ i, ∑ j, c i j * (v i j + u j)) = 0) :
    (∑ j, d j * u j) + (∑ i, ∑ j, z i j * (v i j + u j)) =
      ∑ i, ∑ j, (z i j - c i j) * v i j := by
  have hz : (∑ i, ∑ j, z i j * u j) = ∑ j, (∑ i, z i j) * u j := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  have hc : (∑ i, ∑ j, c i j * u j) = ∑ j, (d j + ∑ i, z i j) * u j := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hsolve]
  simp only [mul_add, Finset.sum_add_distrib] at hzero ⊢
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [hz]
  rw [hc] at hzero
  simp only [add_mul, Finset.sum_add_distrib] at hzero
  linarith

/-- `State::score`'s second solve removes utility tangents. `hshare` is the
weighted share tangent being zero product by product; `hsolve` is its exact
adjoint solve. Both are explicit premises, with no floating-point tolerance
claim. The reward r may include the firm's probability cotangent and surveys. -/
theorem scalar_softmax_adjoint (w : I → ℝ) (p r v : I → J → ℝ)
    (d u q : J → ℝ)
    (hshare : ∀ j, ∑ i, w i * (p i j *
      (v i j + u j - ∑ k, p i k * (v i k + u k))) = 0)
    (hsolve : ∀ j, ∑ i, w i * (p i j * (q j - ∑ k, p i k * q k)) =
      d j + ∑ i, w i * (p i j * (r i j - ∑ k, p i k * r i k))) :
    (∑ j, d j * u j) +
      (∑ i, ∑ j, (w i * (p i j * (r i j - ∑ k, p i k * r i k))) * (v i j + u j)) =
      ∑ i, ∑ j, (w i * (p i j * (r i j - ∑ k, p i k * r i k)) -
        w i * (p i j * (q j - ∑ k, p i k * q k))) * v i j := by
  apply utility_cancellation _ _ _ d u hsolve
  have hi (i : I) :
      (∑ j, (w i * (p i j * (q j - ∑ k, p i k * q k))) * (v i j + u j)) =
      ∑ j, q j * (w i * (p i j * (v i j + u j - ∑ k, p i k * (v i k + u k)))) := by
    calc
      _ = w i * ∑ j, p i j * (q j - ∑ k, p i k * q k) * (v i j + u j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [← softmax_pairing, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
  simp_rw [hi]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hshare, mul_zero, Finset.sum_const_zero]

end MathEconLib.Examples.Econometrics.PetrinPullback
