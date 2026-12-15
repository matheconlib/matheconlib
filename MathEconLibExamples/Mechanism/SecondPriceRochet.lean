/-
Copyright (c) 2026 Arthur Freitas Ramos and Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, Bradford Cowgill
-/
module

public import MathEconLib.Mechanism.CyclicMonotonicity.Efficiency
public import MathEconLibExamples.Mechanism.SecondPricePivot
import Mathlib.Tactic.FinCases

/-!
# Rochet transfers for the two-bidder second-price auction

The second-price auction in `MathEconLibExamples.Mechanism.SecondPricePivot` awards the good to
the higher bid, with bidder zero taking ties. That award rule maximizes total value, so by
`sliceCyclicallyMonotone_of_isTotalValueMaximizingOn` it is slice-cyclically monotone, and
Rochet's transfers implement it.

With both anchors at zero, the Rochet and pivot payments agree at every bid profile. At a fixed
rival bid, every winning report gives the same Rochet payment, which is bounded above by each
winning bid. Bidder zero can win by matching the rival bid. Bidder one can win at bids arbitrarily
close above it. A loser gets the same outcome as at the zero anchor and therefore pays zero.
For the lower bound, Rochet maximality applies to the DSIC pivot auction because its payments
also vanish at zero bids.

## Main statements

* `sliceCyclicallyMonotone_winner`: the second-price award rule is slice-cyclically monotone.
* `isDSIC_rochetAuction`: Rochet transfers implement it.
* `payment_rochetAuction_eq_pivot`: the anchored Rochet and pivot payments agree at every bid
  profile.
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
abbrev value (i : Fin 2) (t : ℝ≥0) (w : Fin 2) : ℝ := SecondPricePivot.value i t w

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

private theorem payment_rochetAuction_le_bid (i : Fin 2) (r : Fin 2 → ℝ≥0) :
    rochetAuction.payment i r ≤ (r i : ℝ) := by
  have hvalue (w : Fin 2) : 0 ≤ value i (r i) w ∧ value i (r i) w ≤ (r i : ℝ) := by
    by_cases h : w = i <;> simp [value, SecondPricePivot.value, h]
  refine (payment_rochet_bounds sliceCyclicallyMonotone_winner 0 r i).2.trans ?_
  unfold misreportLoss
  exact (sub_le_self _ (hvalue _).1).trans (hvalue _).2

private theorem payment_rochetAuction_update_eq_of_winner_eq
    (i : Fin 2) (r : Fin 2 → ℝ≥0) (b : ℝ≥0)
    (h : winner (Function.update r i b) = winner r) :
    rochetAuction.payment i (Function.update r i b) = rochetAuction.payment i r := by
  have h' : rochetAuction.outcome (Function.update r i b) =
      rochetAuction.outcome (Function.update r i (r i)) := by
    simpa only [rochetAuction, outcome_rochet, Function.update_eq_self] using h
  simpa only [Function.update_eq_self] using
    isDSIC_rochetAuction.payment_eq_of_outcome_eq i r h'

/-- With zero bid anchors, Rochet payments agree with the pivot auction's payments for every
bidder at every bid profile. -/
theorem payment_rochetAuction_eq_pivot (i : Fin 2) (r : Fin 2 → ℝ≥0) :
    rochetAuction.payment i r = auction.payment i r := by
  refine le_antisymm ?_ (payment_le_payment_rochet (M := auction)
    SecondPricePivot.isDSIC 0 payment_update_zero i r)
  rw [SecondPricePivot.payment]
  split_ifs with hw
  · have hle (b : ℝ≥0) (h : winner (Function.update r i b) = winner r) :
        rochetAuction.payment i r ≤ (b : ℝ) := by
      rw [← payment_rochetAuction_update_eq_of_winner_eq i r b h]
      simpa only [Function.update_self] using
        payment_rochetAuction_le_bid i (Function.update r i b)
    fin_cases i
    · have hw' : winner (Function.update r 0 (r 1)) = winner r := by
        rw [hw]
        simp [winner]
      simpa [other] using hle (r 1) hw'
    · change rochetAuction.payment 1 r ≤ (r 0 : ℝ)
      apply le_of_not_gt
      intro hpay
      obtain ⟨b, hc, hb⟩ := exists_between hpay
      let bid : ℝ≥0 := ⟨b, (r 0).property.trans hc.le⟩
      have hbid : r 0 < bid := hc
      have hw' : winner (Function.update r 1 bid) = winner r := by
        rw [hw]
        simp [winner, not_le_of_gt hbid]
      exact (not_le_of_gt hb) (hle bid hw')
  · have hlose : winner (Function.update r i 0) = winner r := by
      fin_cases i
      · have hr : ¬ r 1 ≤ r 0 := fun h ↦ hw (by simp [winner, h])
        have hr0 : ¬ r 1 ≤ 0 := fun h ↦ hr (h.trans zero_le)
        simp [winner, hr, hr0]
      · have hr : r 1 ≤ r 0 := le_of_not_gt fun h ↦ hw (by simp [winner, not_le_of_gt h])
        simp [winner, hr]
    have hzero : rochetAuction.payment i (Function.update r i 0) = 0 :=
      payment_rochet_update_anchor sliceCyclicallyMonotone_winner 0 r i
    exact ((payment_rochetAuction_update_eq_of_winner_eq i r 0 hlose).symm.trans hzero).le

/-- The bids `(2, 1)`. -/
def twoOne : Fin 2 → ℝ≥0 := fun i ↦ if i = 0 then 2 else 1

/-- At bids `(2, 1)`, Rochet's transfers charge the winner the losing bid and the loser nothing,
matching the second-price auction. -/
theorem payment_rochetAuction_two_one :
    rochetAuction.payment 0 twoOne = 1 ∧ rochetAuction.payment 1 twoOne = 0 := by
  simp only [payment_rochetAuction_eq_pivot]
  exact ⟨SecondPricePivot.two_one.2.1, SecondPricePivot.two_one.2.2.1⟩

end MathEconLib.Examples.Mechanism.SecondPriceRochet
