/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.Mechanism.CyclicMonotonicity.Efficiency
public import MathEconLibExamples.Mechanism.SecondPricePivot
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Rochet transfers for the two-bidder second-price auction

The second-price auction in `MathEconLibExamples.Mechanism.SecondPricePivot` awards the good to
the higher bid, with bidder zero taking ties. That award rule maximizes total value, so by
`sliceCyclicallyMonotone_of_isTotalValueMaximizingOn` it is slice-cyclically monotone, and
Rochet's transfers implement it. This step uses only the maximization property, not the pivot
auction's incentive compatibility.

With both anchors at the zero bid, Rochet's transfers charge the winner at bids `(2, 1)` exactly
the losing bid `1`, and the loser nothing, as in Vickrey's auction:

* The path of reports `0 → 1 → 2` for bidder zero has misreport losses `1` and `0`, so the
  Rochet payment is at most `1`.
* The pivot auction is DSIC and charges nothing to a bidder who bids zero, so by maximality of
  Rochet payments among such mechanisms (`payment_le_payment_rochet`) the Rochet payment is at
  least the pivot payment `1`.
* For bidder one, the direct arrows to and from the anchor already pin the payment at `0`.

## Main statements

* `sliceCyclicallyMonotone_winner`: the second-price award rule is slice-cyclically monotone.
* `isDSIC_rochetAuction`: Rochet transfers implement it.
* `payment_rochetAuction_two_one`: at bids `(2, 1)` the winner pays `1` and the loser `0`.

## References

William Vickrey (1961), *Counterspeculation, Auctions, and Competitive Sealed Tenders*.
[DOI](https://doi.org/10.1111/j.1540-6261.1961.tb02789.x).
-/

@[expose] public section

noncomputable section

namespace MathEconLib.Examples.Mechanism.SecondPriceRochet

open MathEconLib.Mechanism MathEconLib.Mechanism.DirectMechanism.Quasilinear
open MathEconLib.Examples.Mechanism.SecondPricePivot
open scoped NNReal

/-- Bidder `i` with value `t` values only receiving the good, at `t`. -/
def value (i : Fin 2) (t : ℝ≥0) (w : Fin 2) : ℝ := if w = i then (t : ℝ) else 0

/-- The second-price award rule is slice-cyclically monotone, because it maximizes total value. -/
theorem sliceCyclicallyMonotone_winner : SliceCyclicallyMonotone value winner :=
  sliceCyclicallyMonotone_of_isTotalValueMaximizingOn (M := auction) winner_maximizes

/-- The second-price award rule with Rochet transfers anchored at zero bids. -/
def rochetAuction : DirectMechanism (Fin 2) (fun _ ↦ ℝ≥0) (Fin 2) := rochet value winner 0

theorem isDSIC_rochetAuction : DirectMechanism.IsDSIC (.ofPrivate value) rochetAuction :=
  isDSIC_rochet sliceCyclicallyMonotone_winner 0

/-- A bidder who bids zero pays nothing in the pivot auction. -/
theorem payment_update_zero (i : Fin 2) (r : Fin 2 → ℝ≥0) :
    auction.payment i (Function.update r i 0) = 0 := by
  rw [SecondPricePivot.payment]
  fin_cases i
  · by_cases h : r 1 = 0
    · simp [winner, other, h]
    · have : ¬ r 1 ≤ 0 := fun h' ↦ h (le_antisymm h' zero_le)
      simp [winner, this]
  · simp [winner]

/-- The bids `(2, 1)`. -/
def twoOne : Fin 2 → ℝ≥0 := fun i ↦ if i = 0 then 2 else 1

/-- At bids `(2, 1)`, Rochet's transfers charge the winner the losing bid and the loser nothing,
matching the second-price auction. -/
theorem payment_rochetAuction_two_one :
    rochetAuction.payment 0 twoOne = 1 ∧ rochetAuction.payment 1 twoOne = 0 := by
  constructor
  · apply le_antisymm
    · -- The path of reports `0 → 1 → 2`.
      rw [rochetAuction, payment_rochet]
      refine ((sliceCyclicallyMonotone_winner 0 twoOne).pathPotential_le
        (Quiver.Complete.path (twoOne 0) [] 0) (Quiver.Complete.path 0 [1] (twoOne 0))).trans ?_
      norm_num [misreportLoss, value, winner, twoOne, Function.update]
    · -- Maximality of Rochet payments among DSIC payments vanishing at zero bids.
      have hpivot : auction.payment 0 twoOne = 1 := (two_one).2.1
      have hle := payment_le_payment_rochet (M := auction) isDSIC 0
        (fun i r ↦ payment_update_zero i r) 0 twoOne
      rw [hpivot] at hle
      exact hle
  · have hb := payment_rochet_bounds sliceCyclicallyMonotone_winner 0 twoOne 1
    rw [← rochetAuction] at hb
    have h₁ : misreportLoss (value 1) (fun t ↦ winner (Function.update twoOne 1 t))
        (twoOne 1) ((0 : Fin 2 → ℝ≥0) 1) = 0 := by
      norm_num [misreportLoss, value, winner, twoOne, Function.update]
    have h₂ : misreportLoss (value 1) (fun t ↦ winner (Function.update twoOne 1 t))
        ((0 : Fin 2 → ℝ≥0) 1) (twoOne 1) = 0 := by
      norm_num [misreportLoss, value, winner, twoOne, Function.update]
    rw [h₁, h₂, neg_zero] at hb
    exact le_antisymm hb.2 hb.1

end MathEconLib.Examples.Mechanism.SecondPriceRochet
