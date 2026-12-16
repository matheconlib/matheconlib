/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathEconLibExamples.AssetPricing.Bond
import MathEconLibExamples.AssetPricing.DynamicTrading

/-!
# Positive valuation regressions

Check the valuation statements for an arbitrary portfolio space, and the economically
distinct failures at zero cost, zero state weight and without an upper hedge.
-/

open MathEconLib.Examples.Bond

namespace MathEconLibTest.PositiveValuation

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

-- The free unit payoff admits a unique signed valuation, even though it gives an arbitrage.
example : ∃! q : Unit → ℝ, ∀ x : Unit → ℝ, (0 : ℝ) = q ⬝ᵥ x := by
  let c : (Unit → ℝ) →ₗ[ℝ] ℝ := 0
  let D : (Unit → ℝ) →ₗ[ℝ] (Unit → ℝ) := LinearMap.id
  exact (c.existsUnique_dotProduct_comp_iff D (fun _ _ _ ↦ rfl)).mpr Function.surjective_id

-- A receipt at date zero is enough to exclude positive prices, even with no future delivery.
example (c : E →ₗ[ℝ] ℝ) (D : E →ₗ[ℝ] (ι → ℝ)) (x : E) (hc : c x < 0) (hx : D x = 0) :
    ¬∃ q : ι → ℝ, (∀ i, 0 < q i) ∧ ∀ a, c a = q ⬝ᵥ D a :=
  fun h ↦ hc.ne ((c.exists_pos_dotProduct_comp_iff D).mp h x hc.le hx.ge).1

-- With only zero payoffs, the claim paying one has no upper hedge and no real upper price.
example (b : ℝ) :
    ¬IsLUB {r | ∃ q : Unit → ℝ, (∀ i, 0 < q i) ∧
      (∀ x : ℝ, (0 : ℝ →ₗ[ℝ] ℝ) x = q ⬝ᵥ (0 : ℝ →ₗ[ℝ] (Unit → ℝ)) x) ∧
      q ⬝ᵥ (1 : Unit → ℝ) = r} b := by
  have h : ∃ q : Unit → ℝ, (∀ i, 0 < q i) ∧
      ∀ x : ℝ, (0 : ℝ →ₗ[ℝ] ℝ) x = q ⬝ᵥ (0 : ℝ →ₗ[ℝ] (Unit → ℝ)) x :=
    ⟨1, fun _ ↦ one_pos, fun _ ↦ by simp⟩
  rw [LinearMap.isLUB_pos_dotProduct_iff_isGLB _ _ h]
  intro hb
  have hle : b + 1 ≤ b := hb.2 (by
    rintro _ ⟨x, hx, _⟩
    exact (one_pos.not_ge (hx ())).elim)
  exact (lt_add_one b).not_ge hle

example : ¬∃ q : Bool → ℝ, (∀ i, 0 < q i) ∧ ∀ a, cost 0 a = q ⬝ᵥ delivery a := by
  rw [exists_pos_valuation_iff]
  exact lt_irrefl _

example {B : ℝ} (hB : 0 < B) :
    ¬∃ q : Bool → ℝ, (∀ i, 0 < q i) ∧ (∀ a, cost B a = q ⬝ᵥ delivery a) ∧
      q ⬝ᵥ claim = B := by
  rw [exists_pos_valuation_claim_iff hB]
  exact fun h ↦ h.2.ne rfl

open MathEconLib.Examples.DynamicTrading

-- Allowing the next signal as an input creates arbitrage on the very same paths.
example : ¬∀ h, 0 ≤ gains (fun t ω ↦ if t then ω.2 else false) step h →
    gains (fun t ω ↦ if t then ω.2 else false) step h = 0 := by
  intro h
  obtain ⟨z, hz⟩ := lookahead
  have he := h z (by rw [hz]; exact zero_le_one)
  exact one_ne_zero (hz.symm.trans he)

example : ∃ h, wealth history step (1 / 2, h) = asianCall :=
  (asianCall_price _).mpr rfl

end MathEconLibTest.PositiveValuation
