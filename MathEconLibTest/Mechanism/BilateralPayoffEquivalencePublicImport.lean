/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

public import MathEconLib

/-!
# Public-import checks for bilateral-trade payoff equivalence
-/

@[expose] public noncomputable section

open Set
open MathEconLib.BilateralTrade

namespace MathEconLibTest.Mechanism.BilateralPayoffEquivalencePublicImport

variable {E : Environment} {M : BilateralMechanism}

example (hbic : M.IsBayesIC E) (heff : M.IsGainsMaximizing E) {s t : ℝ}
    (hs : s ∈ Icc E.valueLow E.valueHigh) (ht : t ∈ Icc E.valueLow E.valueHigh) :
    M.buyerUtility E t - M.buyerUtility E s = E.buyerWelfare t - E.buyerWelfare s :=
  BilateralMechanism.buyerUtility_sub_eq_buyerWelfare_sub hbic heff hs ht

example (hbic : M.IsBayesIC E) (heff : M.IsGainsMaximizing E) {s t : ℝ}
    (hs : s ∈ Icc E.costLow E.costHigh) (ht : t ∈ Icc E.costLow E.costHigh) :
    M.sellerUtility E t - M.sellerUtility E s = E.sellerWelfare t - E.sellerWelfare s :=
  BilateralMechanism.sellerUtility_sub_eq_sellerWelfare_sub hbic heff hs ht

example (E : Environment) :
    ∃ M : BilateralMechanism, M.IsGainsMaximizing E ∧ ∀ t, M.trade t t = 0 := by
  let M : BilateralMechanism :=
    { trade := fun v c ↦ if c < v then 1 else 0
      trade_mem := by
        intro v c
        split_ifs <;> simp
      buyerPayment := fun _ _ ↦ 0
      sellerReceipt := fun _ _ ↦ 0 }
  refine ⟨M, ?_, fun t ↦ by simp [M]⟩
  intro v _ c _
  change (v - c) * (if c < v then 1 else 0) = max (v - c) 0
  by_cases h : c < v
  · rw [ite_eq_left h, mul_one, max_eq_left (sub_nonneg.mpr h.le)]
  · simp [h, max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]

end MathEconLibTest.Mechanism.BilateralPayoffEquivalencePublicImport
