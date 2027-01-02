/-
Copyright (c) 2026 Yoon-Jong Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoon-Jong Lee
-/
module

public import MathEconLib.ForMathlib.Order.LikelihoodRatio
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Cauchy–Binet 2×2 composition and likelihood-ratio preservation

For finite rectangular arrays `A : X → J → R` and `B : J → Y → R` over a commutative ring `R`
with a finite linearly ordered intermediate index `J`, each 2×2 minor of the matrix product
`C x y = ∑ j, A x j * B j y` expands as the sum over strictly ordered pairs `i < j` of the
products of the corresponding 2×2 minors of `A` and `B`.

Over `ℝ`, if `p ≤lr q` on `J` and the rows of `B` are increasing in `LikelihoodRatioLEOn`, then
every term in the expansion is nonnegative, so `y ↦ ∑ j, p j * B j y` and
`y ↦ ∑ j, q j * B j y` are ordered by `LikelihoodRatioLEOn`. Neither positivity nor
normalization is assumed in this layer; finite probability mixtures supply normalization in
`MathEconLib.Probability.FinDist.LikelihoodRatio`.

## Main statements

* `sum_mul_twoMinor_eq`: Division-free 2×2 Cauchy–Binet identity over an arbitrary `Finset J`
  and commutative ring `R`.
* `cauchyBinet_twoMinor`: Rectangular finite 2×2 Cauchy–Binet composition identity for
  `C x y = ∑ j, A x j * B j y`.
* `LikelihoodRatioLEOn.sum_mul`: Two-row likelihood-ratio preservation under a rowwise
  LR-ordered finite kernel.
* `LikelihoodRatioLEOn.comp_sum`: Rowwise likelihood-ratio composition for rectangular finite
  arrays `A : X → J → ℝ` and `B : J → Y → ℝ` with preordered row and column types.

## References

* Samuel Karlin (1968), *Total Positivity*, Vol. I, Stanford University Press, p. 17
  (basic composition formula).
* Adapted from ideas in `cauchy_binet_tp2` (`AuditedMultitask/TP2.lean`) in Yoon-Jong Lee
  (2026), *Audited Multitask Contracts under Verification Bottlenecks: Phase Transitions,
  Adaptivity Separations, and Complexity Dichotomies*,
  [DOI: 10.5281/zenodo.25028336](https://doi.org/10.5281/zenodo.25028336).

### Third-party license notice

The proof structure of the 2×2 Cauchy–Binet expansion adapts ideas from the MIT-licensed file
`AuditedMultitask/TP2.lean`, whose license notice is retained below:

```text
MIT License

Copyright (c) 2026 Yoon-Jong Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```

## Tags

Cauchy-Binet, total positivity, TP2, likelihood ratio order, composition
-/

@[expose] public section

open BigOperators

/-- **Finite-set 2×2 Cauchy–Binet identity.** Over any commutative ring `R` and finite set `s`
in a linear order `J`, the 2×2 minor of the inner products `∑ j ∈ s, aᵢ j * bₖ j` equals the
sum over strictly ordered pairs `i < j` in `s` of the products of the corresponding 2×2 minors.
This identity requires neither positivity nor normalization. -/
theorem sum_mul_twoMinor_eq {J R : Type*} [LinearOrder J] [CommRing R]
    (s : Finset J) (a₁ a₂ b₁ b₂ : J → R) :
    (∑ j ∈ s, a₁ j * b₁ j) * (∑ j ∈ s, a₂ j * b₂ j) -
      (∑ j ∈ s, a₁ j * b₂ j) * (∑ j ∈ s, a₂ j * b₁ j) =
      ∑ i ∈ s, ∑ j ∈ s with i < j,
        (a₁ i * a₂ j - a₁ j * a₂ i) * (b₁ i * b₂ j - b₂ i * b₁ j) := by
  let F : J → J → R := fun i j ↦
    a₁ i * b₁ i * (a₂ j * b₂ j) - a₁ i * b₂ i * (a₂ j * b₁ j)
  have hdiag : ∀ i, F i i = 0 := fun i ↦ by dsimp [F]; ring
  have hpair : ∀ i j, F i j + F j i =
      (a₁ i * a₂ j - a₁ j * a₂ i) * (b₁ i * b₂ j - b₂ i * b₁ j) :=
    fun i j ↦ by dsimp [F]; ring
  have hlhs :
      (∑ j ∈ s, a₁ j * b₁ j) * (∑ j ∈ s, a₂ j * b₂ j) -
        (∑ j ∈ s, a₁ j * b₂ j) * (∑ j ∈ s, a₂ j * b₁ j) =
        ∑ i ∈ s, ∑ j ∈ s, F i j := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
  have hsplit : ∀ i ∈ s, ∑ j ∈ s, F i j =
      (∑ j ∈ s, if i < j then F i j else 0) + (∑ j ∈ s, if j < i then F i j else 0) := by
    intro i _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, not_lt_of_gt hij]
    · simp [hdiag]
    · simp [hji, not_lt_of_gt hji]
  rw [hlhs, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ if j < i then F i j else 0)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i < j
  · simp [hij, hpair]
  · simp [hij]

/-- **Rectangular 2×2 Cauchy–Binet composition identity** (Karlin 1968, Vol. I, p. 17).
For `C x y = ∑ j, A x j * B j y` over a finite linearly ordered intermediate index `J`, each
2×2 minor of `C` equals the sum over `i < j` of the products of the corresponding 2×2 minors
of `A` and `B`. Holds over any commutative ring without positivity or normalization. -/
theorem cauchyBinet_twoMinor {X J Y R : Type*} [Fintype J] [LinearOrder J] [CommRing R]
    (A : X → J → R) (B : J → Y → R) (x₁ x₂ : X) (y₁ y₂ : Y) :
    (∑ j, A x₁ j * B j y₁) * (∑ j, A x₂ j * B j y₂) -
      (∑ j, A x₁ j * B j y₂) * (∑ j, A x₂ j * B j y₁) =
      ∑ i : J, ∑ j ∈ Finset.univ with i < j,
        (A x₁ i * A x₂ j - A x₁ j * A x₂ i) *
          (B i y₁ * B j y₂ - B i y₂ * B j y₁) :=
  sum_mul_twoMinor_eq Finset.univ (A x₁) (A x₂) (fun j ↦ B j y₁) (fun j ↦ B j y₂)

/-- **Two-row likelihood-ratio preservation under finite composition.**
If `p ≤lr q` on a finite linearly ordered intermediate index `J` and the rows of `B : J → Y → ℝ`
are ordered by `LikelihoodRatioLEOn` on a preordered column type `Y`, then the composed rows
`y ↦ ∑ j, p j * B j y` and `y ↦ ∑ j, q j * B j y` satisfy `LikelihoodRatioLEOn`.

Neither positivity nor normalization is required. -/
theorem LikelihoodRatioLEOn.sum_mul {J Y : Type*} [Fintype J] [LinearOrder J] [Preorder Y]
    {p q : J → ℝ} {B : J → Y → ℝ}
    (hpq : LikelihoodRatioLEOn p q)
    (hB : ∀ i j : J, i ≤ j → LikelihoodRatioLEOn (B i) (B j)) :
    LikelihoodRatioLEOn (fun y ↦ ∑ j, p j * B j y) (fun y ↦ ∑ j, q j * B j y) := by
  intro y₁ y₂ hy
  have hid := sum_mul_twoMinor_eq Finset.univ p q (fun j ↦ B j y₁) (fun j ↦ B j y₂)
  have hnonneg :
      0 ≤ ∑ i : J, ∑ j ∈ Finset.univ with i < j,
        (p i * q j - p j * q i) * (B i y₁ * B j y₂ - B i y₂ * B j y₁) := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦ ?_
    have hij : i ≤ j := le_of_lt (Finset.mem_filter.mp hj).2
    have hA : 0 ≤ p i * q j - p j * q i := by
      linarith [hpq hij]
    have hB' : 0 ≤ B i y₁ * B j y₂ - B i y₂ * B j y₁ := by
      linarith [hB i j hij hy]
    exact mul_nonneg hA hB'
  dsimp only
  rw [mul_comm (∑ j, q j * B j y₁), mul_comm (∑ j, q j * B j y₂)]
  linarith

/-- **Rowwise likelihood-ratio composition for rectangular finite kernels.**
For preordered row and column types `X` and `Y` and a finite linearly ordered intermediate
index `J`, if `A : X → J → ℝ` and `B : J → Y → ℝ` are both rowwise `LikelihoodRatioLEOn`-ordered,
then their finite composition `C x y = ∑ j, A x j * B j y` is rowwise
`LikelihoodRatioLEOn`-ordered. Neither positivity nor normalization is required. -/
theorem LikelihoodRatioLEOn.comp_sum {X J Y : Type*}
    [Preorder X] [Fintype J] [LinearOrder J] [Preorder Y]
    {A : X → J → ℝ} {B : J → Y → ℝ}
    (hA : ∀ x₁ x₂ : X, x₁ ≤ x₂ → LikelihoodRatioLEOn (A x₁) (A x₂))
    (hB : ∀ j₁ j₂ : J, j₁ ≤ j₂ → LikelihoodRatioLEOn (B j₁) (B j₂))
    (x₁ x₂ : X) (hx : x₁ ≤ x₂) :
    LikelihoodRatioLEOn (fun y ↦ ∑ j, A x₁ j * B j y) (fun y ↦ ∑ j, A x₂ j * B j y) :=
  (hA x₁ x₂ hx).sum_mul hB

end
