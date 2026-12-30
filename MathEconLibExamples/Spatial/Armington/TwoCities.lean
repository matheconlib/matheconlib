/-
Copyright (c) 2026 Feng Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Feng Lin
-/
module

public import MathEconLibExamples.Spatial.Armington.Exchange

import Mathlib.Tactic.FinCases

/-!
# Two cities with fixed supply

City 1 has index 0 and city 2 has index 1. From origin `i` to destination `j`, shipments are
`(q j).val i`, deliveries are `(q j).val i / τ i j`, and sales are `p i * (q j).val i`.

Domestic trade is costless, and trade costs between the cities can differ by direction. For every
elasticity of substitution above one, `two_city_equilibrium` gives endowments at which unit producer
prices support a Walrasian equilibrium, together with the shipments. Households compare every
affordable nonnegative shipment bundle, and both markets clear exactly.

For any positive endowments, equilibrium at positive prices requires equal import spending in the
two cities (`import_spending_eq`). As city 1's good becomes relatively more expensive, city 1's
import spending rises relative to city 2's, so there is at most one relative price
(`relative_price_unique`). This file does not prove existence for arbitrary endowments.

`two_city_benchmark` sets the elasticity to two and the trade costs to two and three. Doubling
producer prices doubles every sales value and leaves shipments unchanged. `benchmark_prices_eq`
shows that every equilibrium of this benchmark at positive prices has equal producer prices.
-/

@[expose] public section

set_option autoImplicit false

open MathEconLib.Preferences MathEconLib.RevealedPreference
open MathEconLib.GeneralEquilibrium.PureExchange

namespace MathEconLib.Examples.Spatial.Armington

/-- Write a CES term as the reciprocal of a power with the demand elasticity `σ - 1`. -/
private lemma rpow_one_sub {σ t : ℝ} (ht : 0 < t) : t ^ (1 - σ) = (t ^ (σ - 1))⁻¹ := by
  rw [← neg_sub, Real.rpow_neg ht.le]

/-- For `σ > 1`, costless domestic trade, positive trade costs between the cities, and positive
endowments and prices, an equilibrium requires equal import spending in the two cities. City 1's is
on the left. At unit prices this fixes the ratio of the endowments. -/
theorem import_spending_eq {σ τ₁₂ τ₂₁ : ℝ} (hσ : 1 < σ) (hτ₁₂ : 0 < τ₁₂) (hτ₂₁ : 0 < τ₂₁)
    {Q : Fin 2 → ℝ} (hQ : ∀ j, 0 < Q j) {p : Bundle 2} (hp : ∀ i, 0 < p i) {q : Fin 2 → Orthant 2}
    (h : IsWalrasianEquilibrium (endowment Q) (preferences σ ![![1, τ₁₂], ![τ₂₁, 1]]) p q) :
    p 0 * Q 0 / (1 + (τ₂₁ / (p 0 / p 1)) ^ (σ - 1)) =
      p 1 * Q 1 / (1 + (τ₁₂ * (p 0 / p 1)) ^ (σ - 1)) := by
  have hτ : ∀ i j, 0 < (![![1, τ₁₂], ![τ₂₁, 1]] : Fin 2 → Fin 2 → ℝ) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hτ₁₂, hτ₂₁]
  obtain ⟨hs, hc⟩ := (isWalrasianEquilibrium_iff_share_and_clearing hσ hτ hQ hp q).1 h
  have h0 : p 0 * (q 0).val 0 + p 0 * (q 1).val 0 = p 0 * Q 0 := by
    rw [← mul_add, ← hc 0, Fin.sum_univ_two]
  have hx := hp 0
  have hy := hp 1
  rw [hs 0 0, hs 1 0] at h0
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
    rpow_one_sub hx, rpow_one_sub hy, rpow_one_sub (mul_pos hτ₁₂ hx),
    rpow_one_sub (mul_pos hτ₂₁ hy), Real.mul_rpow hτ₁₂.le hx.le, Real.mul_rpow hτ₂₁.le hy.le] at h0
  rw [Real.div_rpow hτ₂₁.le (div_pos hx hy).le, Real.mul_rpow hτ₁₂.le (div_pos hx hy).le,
    Real.div_rpow hx.le hy.le]
  have := Real.rpow_pos_of_pos hx (σ - 1)
  have := Real.rpow_pos_of_pos hy (σ - 1)
  have := Real.rpow_pos_of_pos hτ₁₂ (σ - 1)
  have := Real.rpow_pos_of_pos hτ₂₁ (σ - 1)
  field_simp at h0 ⊢
  linarith

/-- For any positive endowments, two equilibria at positive prices have the same relative price. As
city 1's good becomes more expensive relative to city 2's, city 1's import spending rises relative
to city 2's, so the two are equal at one relative price at most. -/
theorem relative_price_unique {σ τ₁₂ τ₂₁ : ℝ} (hσ : 1 < σ) (hτ₁₂ : 0 < τ₁₂) (hτ₂₁ : 0 < τ₂₁)
    {Q : Fin 2 → ℝ} (hQ : ∀ j, 0 < Q j) {p p' : Bundle 2} (hp : ∀ i, 0 < p i)
    (hp' : ∀ i, 0 < p' i) {q q' : Fin 2 → Orthant 2}
    (h : IsWalrasianEquilibrium (endowment Q) (preferences σ ![![1, τ₁₂], ![τ₂₁, 1]]) p q)
    (h' : IsWalrasianEquilibrium (endowment Q) (preferences σ ![![1, τ₁₂], ![τ₂₁, 1]]) p' q') :
    p 0 / p 1 = p' 0 / p' 1 := by
  have hϕ : 0 < σ - 1 := by linarith
  let gap (r : ℝ) := r * Q 0 / (1 + (τ₂₁ / r) ^ (σ - 1)) - Q 1 / (1 + (τ₁₂ * r) ^ (σ - 1))
  have hgap : StrictMonoOn gap (Set.Ioi 0) := by
    intro r (hr : 0 < r) r' (hr' : 0 < r') hlt
    have := hQ 0
    have := hQ 1
    dsimp only [gap]
    gcongr
  have hzero {p : Bundle 2} (hp : ∀ i, 0 < p i) {q : Fin 2 → Orthant 2}
      (h : IsWalrasianEquilibrium (endowment Q) (preferences σ ![![1, τ₁₂], ![τ₂₁, 1]]) p q) :
      gap (p 0 / p 1) = 0 := by
    have := import_spending_eq hσ hτ₁₂ hτ₂₁ hQ hp h
    have hy := (hp 1).ne'
    rw [sub_eq_zero, div_mul_eq_mul_div, div_right_comm, this]
    field_simp
  exact hgap.injOn (div_pos (hp 0) (hp 1)) (div_pos (hp' 0) (hp' 1))
    ((hzero hp h).trans (hzero hp' h').symm)

/-- Changing the numeraire leaves the budget set unchanged. -/
private theorem budgetSet_smul_prices {N : ℕ} (e p : Bundle N) {a : ℝ} (ha : 0 < a) :
    budgetSet e (a • p) = budgetSet e p := by
  ext x
  simp [budgetSet, dot, smul_dotProduct, mul_le_mul_iff_right₀ ha]

/-- Multiplying every producer price by `a > 0` preserves equilibrium at the same allocation. Every
sales value `p i * (q j).val i` is multiplied by `a`. -/
theorem isWalrasianEquilibrium_smul_prices {I : Type*} [Fintype I] {N : ℕ} {e : I → Bundle N}
    {P : I → CompletePreference (Orthant N)} {p : Bundle N} {q : I → Orthant N}
    (h : IsWalrasianEquilibrium e P p q) {a : ℝ} (ha : 0 < a) :
    IsWalrasianEquilibrium e P (a • p) q where
  endowment_nonneg := h.endowment_nonneg
  price_nonneg i := mul_nonneg ha.le (h.price_nonneg i)
  price_ne_zero := smul_ne_zero ha.ne' h.price_ne_zero
  budget_feasible i := by rw [budgetSet_smul_prices _ _ ha]; exact h.budget_feasible i
  optimal i y hy := h.optimal i y (by rwa [budgetSet_smul_prices _ _ ha] at hy)
  clearing := h.clearing

/-- For `σ > 1` and any positive costs between the cities, these endowments and shipments are an
equilibrium at unit producer prices. The exponent `ϕ = σ - 1` is the demand elasticity. -/
theorem two_city_equilibrium (σ τ₁₂ τ₂₁ : ℝ) (hσ : 1 < σ) (hτ₁₂ : 0 < τ₁₂) (hτ₂₁ : 0 < τ₂₁) :
    let ϕ := σ - 1
    let D := 2 + τ₁₂ ^ ϕ + τ₂₁ ^ ϕ
    let Q : Fin 2 → ℝ := ![(1 + τ₂₁ ^ ϕ) / D, (1 + τ₁₂ ^ ϕ) / D]
    let τ : Fin 2 → Fin 2 → ℝ := ![![1, τ₁₂], ![τ₂₁, 1]]
    ∃ q : Fin 2 → Orthant 2,
      IsWalrasianEquilibrium (endowment Q) (preferences σ τ) (fun _ => 1) q ∧
      (q 0).val = ![τ₂₁ ^ ϕ / D, 1 / D] ∧ (q 1).val = ![1 / D, τ₁₂ ^ ϕ / D] := by
  intro ϕ D Q τ
  have hτ : ∀ i j, 0 < τ i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [τ, hτ₁₂, hτ₂₁]
  have hQ : ∀ j, 0 < Q j := Fin.forall_fin_two.2
    ⟨show 0 < (1 + τ₂₁ ^ ϕ) / D by positivity, show 0 < (1 + τ₁₂ ^ ϕ) / D by positivity⟩
  let q : Fin 2 → Orthant 2 :=
    ![⟨![τ₂₁ ^ ϕ / D, 1 / D], Fin.forall_fin_two.2
        ⟨show 0 ≤ τ₂₁ ^ ϕ / D by positivity, show 0 ≤ 1 / D by positivity⟩⟩,
      ⟨![1 / D, τ₁₂ ^ ϕ / D], Fin.forall_fin_two.2
        ⟨show 0 ≤ 1 / D by positivity, show 0 ≤ τ₁₂ ^ ϕ / D by positivity⟩⟩]
  refine ⟨q, ?_, rfl, rfl⟩
  rw [isWalrasianEquilibrium_iff_share_and_clearing hσ hτ hQ (fun _ => one_pos)]
  constructor
  · intro j i
    fin_cases j <;> fin_cases i <;>
      simp [Fin.sum_univ_two, Q, τ, q, rpow_one_sub hτ₁₂, rpow_one_sub hτ₂₁] <;>
      field_simp <;> ring
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_two, Q, q] <;> ring

/-- With `σ = 2` and trade costs two and three, each city spends one seventh of world income on
imports at every positive common producer price `p`. City 1 ships `1 / 7` of a unit to city 2,
which receives `1 / 14`. -/
theorem two_city_benchmark {p : ℝ} (hp : 0 < p) :
    ∃ q : Fin 2 → Orthant 2,
      IsWalrasianEquilibrium (endowment ![4 / 7, 3 / 7])
        (preferences 2 ![![1, 2], ![3, 1]]) (fun _ => p) q ∧
      (q 0).val = ![3 / 7, 1 / 7] ∧ (q 1).val = ![1 / 7, 2 / 7] ∧
      (q 1).val 0 / 2 = 1 / 14 := by
  have h := two_city_equilibrium 2 2 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  obtain ⟨q, hq, h0, h1⟩ := h
  refine ⟨q, ?_, h0, h1, by rw [h1]; norm_num⟩
  have hs := isWalrasianEquilibrium_smul_prices hq hp
  rwa [show p • (fun _ : Fin 2 => (1 : ℝ)) = fun _ => p from funext fun _ => by simp] at hs

/-- Every equilibrium of the benchmark at positive prices has equal producer prices. -/
theorem benchmark_prices_eq {p : Bundle 2} (hp : ∀ i, 0 < p i) {q : Fin 2 → Orthant 2}
    (h : IsWalrasianEquilibrium (endowment ![4 / 7, 3 / 7])
      (preferences 2 ![![1, 2], ![3, 1]]) p q) : p 0 = p 1 := by
  obtain ⟨_, h', -⟩ := two_city_benchmark one_pos
  have hQ : ∀ j, 0 < (![4 / 7, 3 / 7] : Fin 2 → ℝ) j := Fin.forall_fin_two.2 (by norm_num)
  have := relative_price_unique one_lt_two two_pos three_pos hQ hp (fun _ => one_pos) h h'
  rwa [div_one, div_eq_one_iff_eq (hp 1).ne'] at this

end MathEconLib.Examples.Spatial.Armington
