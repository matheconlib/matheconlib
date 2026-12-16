/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.AssetMarket.Basic
import MathEconLib.ForMathlib.Analysis.Convex.PositiveValuation

/-!
# Arbitrage, state prices and the value of a single claim

The law of one price makes portfolio cost well defined on the marketed subspace.
No arbitrage also rules out a free positive delivery and a gain today with zero
future delivery. Neither requirement needs a probability law.

With finitely many states, signed state prices characterize the law of one price
and strictly positive ones characterize no arbitrage. As soon as one strictly
positive price vector exists, agreement on the price of a claim is equivalent to
its attainability. Agreement on every claim is equivalent to market completeness.

## Reference

Stephen F. LeRoy and Jan Werner (2014),
[Principles of Financial Economics](https://www.cambridge.org/core/books/principles-of-financial-economics/A69A74BDDD43DC8F4ABD031F7A3848D2),
2nd ed., linear pricing and arbitrage.
-/

@[expose] public section

open Matrix

namespace MathEconLib.AssetMarket.Market

variable {A Ω : Type*} [Fintype A] (M : Market A Ω)

/-- Portfolios with the same delivery have the same cost. -/
def LawOfOnePrice : Prop := ∀ θ η, M.delivery θ = M.delivery η → M.cost θ = M.cost η

/-- A trade that pays weakly positive amounts at both dates and strictly gains
either today or in at least one future state. -/
def IsArbitrage (θ : A → ℝ) : Prop :=
  M.cost θ ≤ 0 ∧ 0 ≤ M.delivery θ ∧ (M.cost θ < 0 ∨ ∃ ω, 0 < M.delivery θ ω)

/-- Absence of statewise arbitrage for unrestricted portfolios. -/
def NoArbitrage : Prop := ¬∃ θ, M.IsArbitrage θ

/-- Every zero-delivery portfolio has zero cost. -/
theorem lawOfOnePrice_iff_ker_le :
    M.LawOfOnePrice ↔ LinearMap.ker M.delivery ≤ LinearMap.ker M.cost := by
  constructor
  · intro h θ hθ
    rw [LinearMap.mem_ker] at hθ ⊢
    exact (h θ 0 (hθ.trans (map_zero M.delivery).symm)).trans (map_zero M.cost)
  · intro h θ η he
    have hz : θ - η ∈ LinearMap.ker M.delivery := by
      rw [LinearMap.mem_ker, map_sub, he, sub_self]
    simpa [LinearMap.mem_ker, map_sub, sub_eq_zero] using h hz

/-- The unique linear price on the marketed subspace agrees with cost on portfolios. -/
theorem lawOfOnePrice_iff_existsUnique_price :
    M.LawOfOnePrice ↔
      ∃! π : M.marketed →ₗ[ℝ] ℝ, ∀ θ, M.cost θ = π (M.delivery.rangeRestrict θ) :=
  (LinearMap.existsUnique_comp_rangeRestrict_iff M.cost M.delivery).symm

/-- A nonpositive cost and a nonnegative delivery must both be zero. -/
theorem noArbitrage_iff :
    M.NoArbitrage ↔ ∀ θ, M.cost θ ≤ 0 → 0 ≤ M.delivery θ → M.cost θ = 0 ∧ M.delivery θ = 0 := by
  constructor
  · intro h θ hθ hD
    constructor
    · exact le_antisymm hθ (le_of_not_gt fun hc ↦ h ⟨θ, hθ, hD, Or.inl hc⟩)
    · exact le_antisymm (fun ω ↦ le_of_not_gt fun hw ↦
        h ⟨θ, hθ, hD, Or.inr ⟨ω, hw⟩⟩) hD
  · rintro h ⟨θ, hc, hD, hθ⟩
    obtain ⟨hc', hD'⟩ := h θ hc hD
    simp [hc', hD'] at hθ

variable {M}

/-- No arbitrage implies the law of one price even for an infinite state space. -/
theorem NoArbitrage.lawOfOnePrice (h : M.NoArbitrage) : M.LawOfOnePrice := by
  apply M.lawOfOnePrice_iff_ker_le.mpr
  intro θ hθ
  rw [LinearMap.mem_ker] at hθ ⊢
  have h' := M.noArbitrage_iff.mp h
  rcases le_total (M.cost θ) 0 with hc | hc
  · exact (h' θ hc hθ.ge).1
  · have he := (h' (-θ) (by simpa using hc) (by simp [hθ])).1
    simpa using he

variable [Fintype Ω] (M)

/-- A signed vector that prices every portfolio by its delivery. Strict positivity
is a separate economic condition. -/
def IsStatePrice (q : Ω → ℝ) : Prop := ∀ θ, M.cost θ = q ⬝ᵥ M.delivery θ

/-- Checking the price equation on each traded asset suffices. -/
theorem isStatePrice_iff_forall_asset (q : Ω → ℝ) :
    M.IsStatePrice q ↔ ∀ a, M.price a = q ⬝ᵥ M.payoff.col a := by
  classical
  constructor
  · intro h a
    simpa only [cost_single_one, delivery_single_one] using h (Pi.single a 1)
  · intro h θ
    have he : M.price = q ᵥ* M.payoff := funext h
    rw [cost_apply, delivery_apply, he, dotProduct_mulVec]

/-- With states as rows, prices are the transpose payoff matrix times state prices. -/
theorem isStatePrice_iff_transpose_mulVec_eq (q : Ω → ℝ) :
    M.IsStatePrice q ↔ M.payoffᵀ *ᵥ q = M.price := by
  rw [isStatePrice_iff_forall_asset, mulVec_transpose]
  exact ⟨fun h ↦ (funext h).symm, fun h a ↦ congrFun h.symm a⟩

theorem lawOfOnePrice_iff_exists_isStatePrice :
    M.LawOfOnePrice ↔ ∃ q, M.IsStatePrice q :=
  (M.cost.exists_dotProduct_comp_iff M.delivery).symm

/-- **First fundamental theorem of asset pricing.** No bond or prior is required. -/
theorem noArbitrage_iff_exists_pos_isStatePrice :
    M.NoArbitrage ↔ ∃ q, (∀ ω, 0 < q ω) ∧ M.IsStatePrice q :=
  M.noArbitrage_iff.trans (M.cost.exists_pos_dotProduct_comp_iff M.delivery).symm

/-- **Single-claim valuation.** Existence prevents vacuous agreement in a market
with arbitrage. -/
theorem mem_marketed_iff_forall_pos_isStatePrice_eq
    (h : ∃ q, (∀ ω, 0 < q ω) ∧ M.IsStatePrice q) (y : Ω → ℝ) :
    y ∈ M.marketed ↔ ∀ p q, (∀ ω, 0 < p ω) → M.IsStatePrice p →
      (∀ ω, 0 < q ω) → M.IsStatePrice q → p ⬝ᵥ y = q ⬝ᵥ y :=
  M.cost.mem_range_iff_forall_pos_dotProduct_eq M.delivery h y

/-- **Second fundamental theorem of asset pricing.** Under no arbitrage,
strictly positive state prices are unique exactly in complete markets. -/
theorem isComplete_iff_existsUnique_pos_isStatePrice (h : M.NoArbitrage) :
    M.IsComplete ↔ ∃! q, (∀ ω, 0 < q ω) ∧ M.IsStatePrice q :=
  M.isComplete_iff_surjective.trans
    (M.cost.existsUnique_pos_dotProduct_comp_iff M.delivery (M.noArbitrage_iff.mp h)).symm

/-- The analogous uniqueness result for signed prices needs just the law of one price. -/
theorem isComplete_iff_existsUnique_isStatePrice (h : M.LawOfOnePrice) :
    M.IsComplete ↔ ∃! q, M.IsStatePrice q :=
  M.isComplete_iff_surjective.trans (M.cost.existsUnique_dotProduct_comp_iff M.delivery h).symm

variable {M} {q : Ω → ℝ}

/-- The cost of any replication of the unit claim is its coordinate price. -/
theorem IsStatePrice.cost_eq_of_delivery_single [DecidableEq Ω] (h : M.IsStatePrice q)
    {θ : A → ℝ} {ω : Ω} (he : M.delivery θ = Pi.single ω 1) : M.cost θ = q ω := by
  rw [h θ, he, dotProduct_single_one]

/-- A traded claim paying one in every state fixes the sum of state prices. -/
theorem IsStatePrice.cost_eq_sum_of_delivery_one (h : M.IsStatePrice q)
    {θ : A → ℝ} (he : M.delivery θ = 1) : M.cost θ = ∑ ω, q ω := by
  simp [h θ, he, dotProduct]

end MathEconLib.AssetMarket.Market
