/-
Copyright (c) 2026 Ruiz Chen, Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ruiz Chen, Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Pi
import Mathlib.Tactic.Ring

/-!
# Likelihood-ratio algebra on ordered domains

Extracted from Ruiz Chen's real-line development in #23 at MathEconLib
`6795adb2db3a7ee7295d4c6481c13b06a95d4527`. The cross-product criterion
needs only a preorder; the pairwise sign argument needs a linear order.
There is no normalization, measure, or full-support assumption in this layer.
The original real-line names remain compatibility declarations in
`ForMathlib.StochasticOrder`.
-/

@[expose] public section

/-- The likelihood-ratio order `p ≤lr q` on real weights `p q : α → ℝ`:
for all `x ≤ y`, `q x * p y ≤ q y * p x`. For a compared pair with
`0 < p x` and `0 < p y`, this is equivalent to `q x / p x ≤ q y / p y`.

This is a pointwise condition on chosen real weights. For probability laws on
the real line, the likelihood-ratio order asks for density representatives with
respect to a common dominating measure that satisfy this condition. -/
def LikelihoodRatioLEOn {α : Type*} [Preorder α] (p q : α → ℝ) : Prop :=
  ∀ ⦃x y : α⦄, x ≤ y → q x * p y ≤ q y * p x

/-- The likelihood-ratio order is reflexive. -/
theorem LikelihoodRatioLEOn.refl {α : Type*} [Preorder α] (p : α → ℝ) : LikelihoodRatioLEOn p p :=
  fun x y _ => (mul_comm (p x) (p y)).le

/-- The likelihood-ratio order is preserved by nonnegative constant rescaling. -/
theorem LikelihoodRatioLEOn.const_mul {α : Type*} [Preorder α] {p q : α → ℝ}
    (hlr : LikelihoodRatioLEOn p q) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    LikelihoodRatioLEOn (fun x => c * p x) (fun x => d * q x) := by
  intro x y hxy
  dsimp only
  calc d * q x * (c * p y) = d * c * (q x * p y) := by ring
    _ ≤ d * c * (q y * p x) :=
        mul_le_mul_of_nonneg_left (hlr hxy) (mul_nonneg hd hc)
    _ = d * q y * (c * p x) := by ring

/-- `p ≤lr r · p` for nonnegative `p` and nondecreasing `r`. -/
theorem LikelihoodRatioLEOn.of_monotone_mul {α : Type*} [Preorder α] {p r : α → ℝ} (hp0 : 0 ≤ p)
    (hr : Monotone r) : LikelihoodRatioLEOn p (fun x => r x * p x) := by
  intro x y hxy
  dsimp only
  calc r x * p x * p y = r x * (p x * p y) := by ring
    _ ≤ r y * (p x * p y) :=
        mul_le_mul_of_nonneg_right (hr hxy) (mul_nonneg (hp0 x) (hp0 y))
    _ = r y * p y * p x := by ring

/-- For `p ≤lr q` and monotone `g`, the product
`(g x - g y) * (q x * p y - p x * q y)` is nonnegative.
Both differences are nonpositive when `x ≤ y` and nonnegative when `y ≤ x`. -/
theorem LikelihoodRatioLEOn.sub_mul_sub_nonneg {α : Type*} [LinearOrder α] {p q g : α → ℝ}
    (hlr : LikelihoodRatioLEOn p q)
    (hg : Monotone g) (x y : α) :
    0 ≤ (g x - g y) * (q x * p y - p x * q y) := by
  rcases le_total x y with hxy | hxy
  · -- both factors are ≤ 0
    have h1 : g x ≤ g y := hg hxy
    have h2 : q x * p y ≤ p x * q y := (hlr hxy).trans_eq (mul_comm _ _)
    calc (0 : ℝ) ≤ (g y - g x) * (p x * q y - q x * p y) :=
          mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)
      _ = (g x - g y) * (q x * p y - p x * q y) := by ring
  · -- both factors are ≥ 0
    have h1 : g y ≤ g x := hg hxy
    have h2 : p x * q y ≤ q x * p y := (mul_comm (p x) (q y)).trans_le (hlr hxy)
    exact mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)

end
