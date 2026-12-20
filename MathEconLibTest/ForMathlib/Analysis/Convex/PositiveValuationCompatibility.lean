/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathEconLib

/-!
# Public statements for positive valuation

Use only the library import to check the valuation, spanning and hedging results
used by one-period markets. The example markets have separate regression tests.
-/

namespace MathEconLibTest.PositiveValuationCompatibility

example {K E F G : Type*} [Ring K] [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]
    [Module K E] [Module K F] [Module K G] (c : E →ₗ[K] G) (D : E →ₗ[K] F) :
    (∃! f : LinearMap.range D →ₗ[K] G, ∀ x, c x = f (D.rangeRestrict x)) ↔
      ∀ x y, D x = D y → c x = c y :=
  c.existsUnique_comp_rangeRestrict_iff D

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]

example (S : Submodule ℝ (ι → ℝ)) :
    (∃ q : ι → ℝ, (∀ i, 0 < q i) ∧ ∀ x ∈ S, q ⬝ᵥ x = 0) ↔
      ∀ x ∈ S, 0 ≤ x → x = 0 :=
  S.exists_pos_dotProduct_eq_zero_iff

example (c : E →ₗ[ℝ] ℝ) (D : E →ₗ[ℝ] (ι → ℝ)) :
    (∃ q : ι → ℝ, (∀ i, 0 < q i) ∧ ∀ x, c x = q ⬝ᵥ D x) ↔
      ∀ x, c x ≤ 0 → 0 ≤ D x → c x = 0 ∧ D x = 0 :=
  c.exists_pos_dotProduct_comp_iff D

example (c : E →ₗ[ℝ] ℝ) (D : E →ₗ[ℝ] (ι → ℝ)) :
    (∃ q : ι → ℝ, ∀ x, c x = q ⬝ᵥ D x) ↔ ∀ x y, D x = D y → c x = c y :=
  c.exists_dotProduct_comp_iff D

example (c : E →ₗ[ℝ] ℝ) (D : E →ₗ[ℝ] (ι → ℝ))
    (hna : ∀ x, c x ≤ 0 → 0 ≤ D x → c x = 0 ∧ D x = 0) :
    (∃! q : ι → ℝ, (∀ i, 0 < q i) ∧ ∀ x, c x = q ⬝ᵥ D x) ↔ Function.Surjective D :=
  c.existsUnique_pos_dotProduct_comp_iff D hna

example (c : E →ₗ[ℝ] ℝ) (D : E →ₗ[ℝ] (ι → ℝ))
    (h : ∀ x y, D x = D y → c x = c y) :
    (∃! p : ι → ℝ, ∀ x, c x = p ⬝ᵥ D x) ↔ Function.Surjective D :=
  c.existsUnique_dotProduct_comp_iff D h

variable (c : E →ₗ[ℝ] ℝ) (D : E →ₗ[ℝ] (ι → ℝ))

example (h : ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ ∀ x, c x = p ⬝ᵥ D x) (y : ι → ℝ) :
    y ∈ LinearMap.range D ↔ ∀ p q : ι → ℝ,
      (∀ i, 0 < p i) → (∀ x, c x = p ⬝ᵥ D x) →
      (∀ i, 0 < q i) → (∀ x, c x = q ⬝ᵥ D x) → p ⬝ᵥ y = q ⬝ᵥ y :=
  c.mem_range_iff_forall_pos_dotProduct_eq D h y

example (h : ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ ∀ x, c x = p ⬝ᵥ D x)
    {y : ι → ℝ} (hy : y ∉ LinearMap.range D) (r : ℝ) :
    (∃ q : ι → ℝ, (∀ i, 0 < q i) ∧ (∀ x, c x = q ⬝ᵥ D x) ∧ q ⬝ᵥ y = r) ↔
      (∀ x, D x ≤ y → c x < r) ∧ (∀ x, y ≤ D x → r < c x) :=
  c.exists_pos_dotProduct_eq_iff_of_notMem_range D h hy r

example (h : ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ ∀ x, c x = p ⬝ᵥ D x)
    (y : ι → ℝ) (b : ℝ) :
    IsLUB {r | ∃ q : ι → ℝ, (∀ i, 0 < q i) ∧ (∀ x, c x = q ⬝ᵥ D x) ∧ q ⬝ᵥ y = r} b ↔
      IsGLB {r | ∃ x, y ≤ D x ∧ c x = r} b :=
  c.isLUB_pos_dotProduct_iff_isGLB D h y b

example (h : ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ ∀ x, c x = p ⬝ᵥ D x)
    (y : ι → ℝ) (b : ℝ) :
    IsGLB {r | ∃ q : ι → ℝ, (∀ i, 0 < q i) ∧ (∀ x, c x = q ⬝ᵥ D x) ∧ q ⬝ᵥ y = r} b ↔
      IsLUB {r | ∃ x, D x ≤ y ∧ c x = r} b :=
  c.isGLB_pos_dotProduct_iff_isLUB D h y b

end MathEconLibTest.PositiveValuationCompatibility
