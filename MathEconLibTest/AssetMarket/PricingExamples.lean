/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathEconLibExamples.AssetMarket.Pricing
import Mathlib.Tactic.NormNum

/-!
# One-security pricing without a bond and gains at different dates
-/

namespace MathEconLibTest.AssetMarket.PricingExamples

open MathEconLib.Examples

example : WithoutBond.market.NoArbitrage ∧ (1 : Fin 2 → ℝ) ∉ WithoutBond.market.marketed :=
  ⟨WithoutBond.noArbitrage, WithoutBond.one_notMem_marketed⟩

example : ¬∃ q, (∀ i, 0 < q i) ∧ WithoutBond.market.IsStatePrice q ∧ ∑ i, q i = 1 := by
  rw [WithoutBond.exists_pos_isStatePrice_sum_iff]
  norm_num

open DatedGains

example : free.LawOfOnePrice ∧ ¬free.NoArbitrage :=
  ⟨free_lawOfOnePrice, fun h ↦ h ⟨_, free_arbitrage⟩⟩

example : ¬copies.NoArbitrage ∧ ¬copies.LawOfOnePrice ∧
    copies.cost ![1, -1] = -1 ∧ copies.delivery ![1, -1] = 0 :=
  ⟨fun h ↦ h ⟨_, copies_arbitrage⟩, copies_not_lawOfOnePrice, copies_profit, copies_delivery⟩

end MathEconLibTest.AssetMarket.PricingExamples
