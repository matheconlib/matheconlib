/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

public import MathEconLib.AssetMarket.ClaimPricing
public import MathEconLibExamples.AssetMarket.Pricing

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Adding a security to the two-state bond market

A duplicate of the bond must trade for the existing price of `3/4`. The missing
Arrow claim can trade for any quote strictly between `0` and `3/4`. One bond
attains the upper hedge bound, and zero bonds attain the lower hedge bound.
Both endpoint quotes allow arbitrage.
-/

@[expose] public section

namespace MathEconLib.Examples.TwoState

private theorem bondOnly_cost (θ : Unit → ℝ) : bondOnly.cost θ = 3 / 4 * θ () := by
  simp [AssetMarket.Market.cost_apply, bondOnly, dotProduct]

private theorem arrow_le_bondOnly_delivery_iff (θ : Unit → ℝ) :
    ![1, 0] ≤ bondOnly.delivery θ ↔ 1 ≤ θ () := by
  constructor
  · intro h
    simpa [bondOnly_delivery] using h 0
  · intro h i
    fin_cases i
    · simpa [bondOnly_delivery] using h
    · simpa [bondOnly_delivery] using zero_le_one.trans h

/-- Relisting the bond at any other quote creates an arbitrage. -/
theorem noArbitrage_adjoinBond_iff (r : ℝ) :
    (bondOnly.adjoinClaim 1 r).NoArbitrage ↔ r = 3 / 4 := by
  have h : bondOnly.delivery (fun _ ↦ 1) = 1 := funext fun i ↦ bondOnly_delivery _ i
  rw [bondOnly.noArbitrage_adjoinClaim_iff_of_delivery_eq bondOnly_noArbitrage h,
    bondOnly_cost, mul_one]

/-- The missing Arrow claim has an open interval of admissible quotes. -/
theorem noArbitrage_adjoinArrow_iff (r : ℝ) :
    (bondOnly.adjoinClaim ![1, 0] r).NoArbitrage ↔ 0 < r ∧ r < 3 / 4 := by
  rw [bondOnly.noArbitrage_adjoinClaim_iff_of_notMem_marketed
    bondOnly_noArbitrage unit_claim_notMem]
  constructor
  · rintro ⟨hl, hu⟩
    have h0 : bondOnly.delivery (fun _ ↦ 0) ≤ ![1, 0] := by
      intro i
      fin_cases i <;> norm_num [bondOnly_delivery]
    have h1 := (arrow_le_bondOnly_delivery_iff (fun _ ↦ 1)).mpr le_rfl
    simpa [bondOnly_cost] using And.intro (hl _ h0) (hu _ h1)
  · rintro ⟨hl, hu⟩
    constructor
    · intro θ hθ
      have h : θ () ≤ 0 := by simpa [bondOnly_delivery] using hθ 1
      rw [bondOnly_cost]
      exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h).trans_lt hl
    · intro θ hθ
      have h : 1 ≤ θ () := (arrow_le_bondOnly_delivery_iff θ).mp hθ
      rw [bondOnly_cost]
      exact hu.trans_le (by simpa using mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (3 / 4 : ℝ)))

/-- One bond attains the superhedge cost at the supremum of admissible Arrow quotes. -/
theorem isLUB_adjoinArrow_quotes :
    IsLUB {r | (bondOnly.adjoinClaim ![1, 0] r).NoArbitrage} (3 / 4) := by
  apply (bondOnly.isLUB_noArbitrage_adjoinClaim_iff_isGLB
    bondOnly_noArbitrage ![1, 0] (3 / 4)).mpr
  have h : IsLeast {r | ∃ θ, ![1, 0] ≤ bondOnly.delivery θ ∧ bondOnly.cost θ = r}
      (3 / 4 : ℝ) := by
    constructor
    · exact ⟨fun _ ↦ 1, (arrow_le_bondOnly_delivery_iff _).mpr le_rfl,
        by simp [bondOnly_cost]⟩
    · rintro r ⟨θ, hθ, rfl⟩
      have h : 1 ≤ θ () := (arrow_le_bondOnly_delivery_iff θ).mp hθ
      rw [bondOnly_cost]
      simpa using mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (3 / 4 : ℝ))
  exact h.isGLB

/-- Zero bonds attain the subhedge cost at the infimum of admissible Arrow quotes. -/
theorem isGLB_adjoinArrow_quotes :
    IsGLB {r | (bondOnly.adjoinClaim ![1, 0] r).NoArbitrage} 0 := by
  apply (bondOnly.isGLB_noArbitrage_adjoinClaim_iff_isLUB
    bondOnly_noArbitrage ![1, 0] 0).mpr
  have h : IsGreatest {r | ∃ θ, bondOnly.delivery θ ≤ ![1, 0] ∧ bondOnly.cost θ = r}
      (0 : ℝ) := by
    constructor
    · refine ⟨0, ?_, by simp⟩
      intro i
      fin_cases i <;> norm_num [bondOnly_delivery]
    · rintro r ⟨θ, hθ, rfl⟩
      have h : θ () ≤ 0 := by simpa [bondOnly_delivery] using hθ 1
      rw [bondOnly_cost]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) h
  exact h.isLUB

end MathEconLib.Examples.TwoState
