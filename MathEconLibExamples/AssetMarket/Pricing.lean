/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.AssetMarket.Pricing
public import MathEconLibExamples.AssetMarket.TwoState

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# State prices and two ways to violate no arbitrage

The bond and the unit claim have a unique positive price vector. With just the bond,
two positive vectors disagree on the unit claim. With one risky security and no bond,
the state-price sums fill an open interval that excludes one. A free unit security has a
well-defined price on every payoff, while two identical securities with different quotes
permit a gain today with no future exposure.
-/

@[expose] public section

open MathEconLib.AssetMarket

namespace MathEconLib.Examples

namespace TwoState

/-- The bond costs `3/4` and the first unit claim costs `1/4`. -/
theorem price_vector : market.IsStatePrice ![1 / 4, 1 / 2] := by
  rw [Market.isStatePrice_iff_forall_asset]
  intro a
  fin_cases a <;> norm_num [market, dotProduct, Fin.sum_univ_two, Matrix.col]

theorem noArbitrage : market.NoArbitrage := by
  apply market.noArbitrage_iff_exists_pos_isStatePrice.mpr
  refine ⟨_, ?_, price_vector⟩
  intro ω
  fin_cases ω <;> norm_num

theorem unique_prices : ∃! q, (∀ ω, 0 < q ω) ∧ market.IsStatePrice q :=
  (market.isComplete_iff_existsUnique_pos_isStatePrice noArbitrage).mp complete

theorem bondOnly_noArbitrage : bondOnly.NoArbitrage := by
  apply bondOnly.noArbitrage_iff_exists_pos_isStatePrice.mpr
  refine ⟨![1 / 4, 1 / 2], fun ω ↦ ?_, ?_⟩
  · fin_cases ω <;> norm_num
  · rw [Market.isStatePrice_iff_forall_asset]
    intro a
    norm_num [bondOnly, dotProduct, Fin.sum_univ_two, Matrix.col]

/-- Use claim-level valuation to obtain disagreement on this particular claim. -/
theorem different_unit_values :
    ∃ p q, (∀ ω, 0 < p ω) ∧ bondOnly.IsStatePrice p ∧
      (∀ ω, 0 < q ω) ∧ bondOnly.IsStatePrice q ∧ p 0 ≠ q 0 := by
  have h := bondOnly.noArbitrage_iff_exists_pos_isStatePrice.mp bondOnly_noArbitrage
  have he := mt (bondOnly.mem_marketed_iff_forall_pos_isStatePrice_eq h _).mpr unit_claim_notMem
  push Not at he
  obtain ⟨p, q, hp, hp', hq, hq', hne⟩ := he
  refine ⟨p, q, hp, hp', hq, hq', ?_⟩
  simpa [dotProduct, Fin.sum_univ_two] using hne

end TwoState

namespace WithoutBond

/-- A single security costs three and pays one or two. -/
noncomputable def market : Market Unit (Fin 2) where
  price _ := 3
  payoff := Matrix.of fun i _ ↦ ![1, 2] i

theorem isStatePrice_iff (q : Fin 2 → ℝ) :
    market.IsStatePrice q ↔ 3 = q 0 + 2 * q 1 := by
  simp [Market.isStatePrice_iff_forall_asset, market, dotProduct, Fin.sum_univ_two,
    Matrix.col, mul_comm]

/-- The finite FTAP only asks for positive prices. The vector here has mass two. -/
theorem noArbitrage : market.NoArbitrage := by
  apply market.noArbitrage_iff_exists_pos_isStatePrice.mpr
  refine ⟨1, fun _ ↦ one_pos, (isStatePrice_iff _).mpr ?_⟩
  norm_num

/-- Positive state prices assign the hypothetical unit bond every value in
`(3/2, 3)`. In particular none of them is a probability vector. -/
theorem exists_pos_isStatePrice_sum_iff (b : ℝ) :
    (∃ q, (∀ i, 0 < q i) ∧ market.IsStatePrice q ∧ ∑ i, q i = b) ↔
      3 / 2 < b ∧ b < 3 := by
  simp only [isStatePrice_iff, Fin.sum_univ_two]
  constructor
  · rintro ⟨q, hq, h, rfl⟩
    constructor <;> linarith [hq 0, hq 1]
  · rintro ⟨hl, hu⟩
    refine ⟨![2 * b - 3, 3 - b], fun i ↦ ?_, ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith
    · simp
      ring
    · simp
      ring

/-- Replicating a bond would fix its cost under every state price. -/
theorem one_notMem_marketed : (1 : Fin 2 → ℝ) ∉ market.marketed := by
  rintro ⟨θ, hθ⟩
  obtain ⟨p, _, hp, ep⟩ := (exists_pos_isStatePrice_sum_iff 2).mpr (by norm_num)
  obtain ⟨q, _, hq, eq⟩ := (exists_pos_isStatePrice_sum_iff (5 / 2)).mpr (by norm_num)
  have h := (hp.cost_eq_sum_of_delivery_one hθ).symm.trans (hq.cost_eq_sum_of_delivery_one hθ)
  rw [ep, eq] at h
  norm_num at h

end WithoutBond

namespace DatedGains

/-- The only security trades for free and pays one unit. -/
noncomputable def free : Market Unit Unit where
  price _ := 0
  payoff := 1

/-- All payoffs have a single signed price, namely zero. -/
theorem free_lawOfOnePrice : free.LawOfOnePrice :=
  free.lawOfOnePrice_iff_exists_isStatePrice.mpr ⟨0, fun θ ↦ by
    simp [Market.cost_apply, free]⟩

theorem free_arbitrage : free.IsArbitrage (Pi.single () 1) := by
  unfold Market.IsArbitrage
  rw [Market.cost_single_one, Market.delivery_single_one]
  refine ⟨le_rfl, ?_, Or.inr ⟨(), ?_⟩⟩
  · intro ω
    cases ω
    simp [free, Matrix.col]
  · simp [free, Matrix.col]

/-- The first asset costs one, the second costs two, and both pay one. -/
noncomputable def copies : Market (Fin 2) Unit where
  price := ![1, 2]
  payoff := Matrix.of fun _ _ ↦ 1

theorem copies_profit : copies.cost ![1, -1] = -1 := by
  norm_num [Market.cost_apply, copies, dotProduct, Fin.sum_univ_two]

theorem copies_delivery : copies.delivery ![1, -1] = 0 := by
  ext ω
  norm_num [Market.delivery_apply, copies, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem copies_arbitrage : copies.IsArbitrage ![1, -1] := by
  unfold Market.IsArbitrage
  rw [copies_profit, copies_delivery]
  exact ⟨by norm_num, le_rfl, Or.inl (by norm_num)⟩

theorem copies_not_lawOfOnePrice : ¬copies.LawOfOnePrice := by
  intro h
  have he := h _ 0 (copies_delivery.trans (map_zero copies.delivery).symm)
  rw [copies_profit, map_zero] at he
  norm_num at he

end DatedGains

end MathEconLib.Examples
