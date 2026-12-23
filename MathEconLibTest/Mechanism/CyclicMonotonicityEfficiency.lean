/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.Mechanism.CyclicMonotonicity.Efficiency
public import MathEconLibExamples.Mechanism.SecondPriceRochet
public import MathEconLibTest.Mechanism.TwoTypeBuyer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Efficiency bridge and payment non-uniqueness

The first section pins the numbers of the second-price application.

The second section is the non-uniqueness control from #378. One buyer has a low type, valuing the
good at `0`, or a high type, valuing it at `2`, and buys only at the high type. Charging any price
`c ∈ [0, 2]` on purchase implements this rule, with zero payment at the low type. The prices `1`
and `2` give different implementing payments that agree at the low type, so on this two-point
domain implementing payments are not unique up to an additive constant. Rochet's payment anchored
at the low type is `2`, the largest. No revenue-equivalence claim is made.
-/

@[expose] public section

open MathEconLib MathEconLib.Mechanism MathEconLib.Mechanism.DirectMechanism
open MathEconLib.Mechanism.DirectMechanism.Quasilinear

namespace MathEconLibTest.Mechanism.CyclicMonotonicityEfficiency

section SecondPrice

open MathEconLib.Examples.Mechanism.SecondPriceRochet

example : SliceCyclicallyMonotone value MathEconLib.Examples.Mechanism.SecondPricePivot.winner :=
  sliceCyclicallyMonotone_winner

example : rochetAuction.payment 0 twoOne = 1 ∧ rochetAuction.payment 1 twoOne = 0 :=
  payment_rochetAuction_two_one

end SecondPrice

section NonUniqueness

/-- The shared two-type valuation for a mechanism with one bidder. -/
def value (_ : Unit) (t buy : Bool) : ℝ := TwoTypeBuyer.value t buy

/-- The shared allocation rule on a one-bidder report profile. -/
def buyIfHigh (r : Unit → Bool) : Bool := TwoTypeBuyer.buyIfHigh (r ())

/-- Charge `c` on purchase and nothing otherwise. -/
def priced (c : ℝ) : DirectMechanism Unit (fun _ ↦ Bool) Bool where
  outcome := buyIfHigh
  transfer _ r := if r () then -c else 0

theorem payment_priced (c : ℝ) (r : Unit → Bool) :
    (priced c).payment () r = if r () then c else 0 := by
  by_cases h : r () <;> simp [priced, Mechanism.payment, h]

/-- Every price between the two type values implements purchase at the high type. -/
theorem isDSIC_priced {c : ℝ} (h₀ : 0 ≤ c) (h₂ : c ≤ 2) :
    IsDSIC (.ofPrivate value) (priced c) := by
  rw [isDSIC_ofPrivate_iff]
  rintro ⟨⟩ r t
  rw [payment_priced, payment_priced]
  cases hr : r () <;> cases t <;>
    simp [priced, buyIfHigh, value, TwoTypeBuyer.value, TwoTypeBuyer.buyIfHigh, hr] <;>
    linarith

/-- Both prices charge nothing at the low type. -/
theorem payment_priced_low (c : ℝ) (r : Unit → Bool) :
    (priced c).payment () (Function.update r () false) = 0 := by
  rw [payment_priced]
  simp

/-- The prices `1` and `2` both implement the rule and agree at the low type, but differ at the
high type: implementing payments are not unique up to a constant. -/
theorem not_unique :
    IsDSIC (.ofPrivate value) (priced 1) ∧ IsDSIC (.ofPrivate value) (priced 2) ∧
      (priced 1).payment () (fun _ ↦ false) = (priced 2).payment () (fun _ ↦ false) ∧
      (priced 1).payment () (fun _ ↦ true) ≠ (priced 2).payment () (fun _ ↦ true) := by
  refine ⟨isDSIC_priced (by norm_num) (by norm_num), isDSIC_priced (by norm_num) (by norm_num),
    ?_, ?_⟩
  · rw [payment_priced, payment_priced]; simp
  · rw [payment_priced, payment_priced]; norm_num

/-- Rochet's payment anchored at the low type charges `2` at the high type, the largest
implementing payment that vanishes at the low type. -/
theorem payment_rochet_high :
    (rochet value buyIfHigh (fun _ ↦ false)).payment () (fun _ ↦ true) = 2 := by
  have hcm : SliceCyclicallyMonotone value buyIfHigh :=
    (exists_isDSIC_iff_sliceCyclicallyMonotone value buyIfHigh).1
      ⟨(priced 2).transfer, isDSIC_priced (by norm_num) le_rfl⟩
  apply le_antisymm
  · have hb := (payment_rochet_bounds hcm (fun _ ↦ false) (fun _ ↦ true) ()).2
    refine hb.trans_eq ?_
    norm_num [misreportLoss, value, TwoTypeBuyer.value, TwoTypeBuyer.buyIfHigh, buyIfHigh]
  · have hle := payment_le_payment_rochet (isDSIC_priced (c := 2) (by norm_num) le_rfl)
      (fun _ ↦ false) (fun _ r ↦ payment_priced_low 2 r) () (fun _ ↦ true)
    change _ ≤ (rochet value buyIfHigh (fun _ ↦ false)).payment () (fun _ ↦ true) at hle
    rw [payment_priced] at hle
    simpa using hle

end NonUniqueness

end MathEconLibTest.Mechanism.CyclicMonotonicityEfficiency
