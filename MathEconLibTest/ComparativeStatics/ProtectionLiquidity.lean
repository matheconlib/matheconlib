/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ComparativeStatics.ProtectionLiquidity
public import MathEconLibTest.ComparativeStatics.ReversibleProtection

/-!
# Paying penalties before recovery

The two-firm example settles at thirteen. Before settlement the planner
must finance seventeen of purchases and one cancellation charge. The full
premium adds three more units upfront.
-/

namespace MathEconLibTest.ProtectionLiquidityExamples

open MathEconLib.ComparativeStatics.IndustrialResilience.ReversibleProtection
open MathEconLibTest.ReversibleProtectionExamples

/-- No dispatch is possible, but cash salvage remains available. -/
@[expose] public def blocked : Facility Bool Bool := ⟨fun _ => .univ, fun _ => 0⟩

private abbrev full := unrestricted Bool Bool
private abbrev model := pair 3 6 1

example : model.liquidity id 0 full (model.unrestricted_nonempty id 0) = 21 := by
  decide +kernel

example : model.bridge id 0 full 16 (model.unrestricted_nonempty id 0) = 5 := by
  decide +kernel

example : model.cashPremium id 0 full 20 = 2 := by decide +kernel
example : model.cashPremium id 0 full 21 = 3 := by decide +kernel

example : ∀ b, model.cashPremium id 0 blocked b < model.premium id 0 := by
  rw [no_cash_suffices_iff, ← Finset.card_eq_zero]
  decide +kernel

-- A fee of four per cancellation makes staging tie immediate installation.
-- The lower peak of immediate installation suffices.
example : (pair 3 6 4).liquidity id 0 full
    ((pair 3 6 4).unrestricted_nonempty id 0) = 16 := by decide +kernel

end MathEconLibTest.ProtectionLiquidityExamples
