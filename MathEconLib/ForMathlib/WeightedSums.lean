/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-!
# Cross-products of finite weighted sums

Summing the product of an antisymmetric weight and a difference over all ordered
pairs gives twice a difference of products of weighted sums.
-/

open scoped BigOperators

namespace Finset

/-- The double sum of the weight cross-product times the difference of values. -/
public theorem sum_sum_cross_mul_sub {ι R : Type*} [CommRing R] (s : Finset ι)
    (a b u : ι → R) :
    (∑ i ∈ s, ∑ j ∈ s, (a i * b j - b i * a j) * (u j - u i)) =
      2 * ((∑ i ∈ s, a i) * (∑ i ∈ s, b i * u i) -
        (∑ i ∈ s, b i) * (∑ i ∈ s, a i * u i)) := by
  have hsum (r t : ι → R) :
      (∑ i ∈ s, ∑ j ∈ s, r i * t j * u j) = (∑ i ∈ s, r i) * (∑ j ∈ s, t j * u j) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [← Finset.sum_mul]
  have hswap (r t : ι → R) :
      (∑ i ∈ s, ∑ j ∈ s, r i * t j * u i) = (∑ j ∈ s, t j) * (∑ i ∈ s, r i * u i) := by
    rw [Finset.sum_comm]
    simp_rw [mul_comm (r _) (t _)]
    exact hsum t r
  simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib, hsum, hswap]
  ring

end Finset
