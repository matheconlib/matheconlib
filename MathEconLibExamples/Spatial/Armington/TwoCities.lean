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
affordable nonnegative shipment bundle, and both markets clear exactly. Conversely, with positive
endowments and trade costs, `endowment_ratio_of_unit_prices` shows that an equilibrium at unit
prices requires equal import spending in the two cities, which fixes the ratio of the endowments.

`two_city_benchmark` sets the elasticity to two and the trade costs to two and three. Doubling
producer prices doubles every sales value and leaves shipments unchanged.
-/

@[expose] public section

set_option autoImplicit false

open MathEconLib.Preferences MathEconLib.RevealedPreference
open MathEconLib.GeneralEquilibrium.PureExchange

namespace MathEconLib.Examples.Spatial.Armington

/-- Write a CES term as the reciprocal of a power with the demand elasticity `σ - 1`. -/
private lemma rpow_one_sub {σ t : ℝ} (ht : 0 < t) : t ^ (1 - σ) = (t ^ (σ - 1))⁻¹ := by
  rw [← neg_sub, Real.rpow_neg ht.le]

/-- For `σ > 1` and positive trade costs, unit producer prices support an equilibrium with positive
endowments only if these are in the ratio of `two_city_equilibrium`. The two sides are what each
city spends on imports. -/
theorem endowment_ratio_of_unit_prices {σ τ₁₂ τ₂₁ : ℝ} (hσ : 1 < σ) (hτ₁₂ : 0 < τ₁₂)
    (hτ₂₁ : 0 < τ₂₁) {Q : Fin 2 → ℝ} (hQ : ∀ j, 0 < Q j) {q : Fin 2 → Orthant 2}
    (h : IsWalrasianEquilibrium (endowment Q) (preferences σ ![![1, τ₁₂], ![τ₂₁, 1]])
      (fun _ => 1) q) :
    Q 0 / (1 + τ₂₁ ^ (σ - 1)) = Q 1 / (1 + τ₁₂ ^ (σ - 1)) := by
  have hτ : ∀ i j, 0 < (![![1, τ₁₂], ![τ₂₁, 1]] : Fin 2 → Fin 2 → ℝ) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hτ₁₂, hτ₂₁]
  obtain ⟨hs, hc⟩ :=
    (isWalrasianEquilibrium_iff_share_and_clearing hσ hτ hQ (fun _ => one_pos) q).1 h
  have h00 := hs 0 0
  have h10 := hs 1 0
  have h0 := hc 0
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one,
    Real.one_rpow, rpow_one_sub hτ₁₂, rpow_one_sub hτ₂₁] at h00 h10 h0
  rw [h00, h10] at h0
  field_simp at h0 ⊢
  linarith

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

end MathEconLib.Examples.Spatial.Armington
