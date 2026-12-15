/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

public import MathEconLib.Mechanism.CyclicMonotonicity.Efficiency
public import MathEconLibExamples.Mechanism.TwoGoodPivot
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Rochet transfers for two additive goods

Two bidders report real per-good values. The allocation from `TwoGoodEfficiency` maximizes
total value over the supply-constrained feasible set, which allows fractional quantities.
The efficiency bridge gives dominant-strategy truthfulness with Rochet transfers anchored at
the zero vector for each bidder.

At reports `(3, 1)` and `(1, 4)`, each bidder receives one good and pays one. Maximality against
the zero-anchored Clarke pivot mechanism gives the lower bounds. For the upper bounds, a bidder
can change its report while preserving the split allocation and its payment. Bidder zero can
report `(1, 0)` because it takes ties. Bidder one can report `(0, b)` for any `b > 1`.
The direct edge from the anchor caps the payment at the reported value of the received good.

## Main statements

* `isDSIC_rochetAuction`: Rochet transfers implement the two-good allocation.
* `split_payments`: both bidders pay one at the split report profile.
-/

@[expose] public section

namespace MathEconLib.Examples.Mechanism.TwoGoodRochet

open MathEconLib.Mechanism TwoGoodEfficiency
open MathEconLib.Mechanism.DirectMechanism.Quasilinear

/-- Read the value of an allocation at a bidder's own type in the two-good private-value model. -/
def ownValue (i : Fin 2) (t : ℝ × ℝ) (x : Allocation) : ℝ :=
  environment.value i (fun _ ↦ t) x

/-- The two-good allocation rule with Rochet transfers anchored at zero reports. -/
noncomputable def rochetAuction : DirectMechanism (Fin 2) (fun _ ↦ ℝ × ℝ) Allocation :=
  rochet ownValue mechanism.outcome (fun _ ↦ (0, 0))

/-- Truthful reporting is weakly dominant for the two-good Rochet mechanism. -/
theorem isDSIC_rochetAuction : DirectMechanism.IsDSIC environment rochetAuction :=
  isDSIC_rochet_of_isTotalValueMaximizingOn (v := ownValue) isTotalValueMaximizingOn
    (fun _ ↦ (0, 0))

private theorem pivot_payment_update_zero (i : Fin 2) (r : Fin 2 → ℝ × ℝ) :
    TwoGoodPivot.auction.payment i (Function.update r i (0, 0)) = 0 := by
  rw [TwoGoodPivot.auction, payment_clarkePivot, TwoGoodPivot.counterfactual,
    Function.update_idem, sub_self]

private theorem pivot_payment_le_rochet (i : Fin 2) (r : Fin 2 → ℝ × ℝ) :
    TwoGoodPivot.auction.payment i r ≤ rochetAuction.payment i r :=
  payment_le_payment_rochet (v := ownValue) TwoGoodPivot.isDSIC (fun _ ↦ (0, 0))
    pivot_payment_update_zero i r

private theorem split_payment_le_loss (i : Fin 2) (t : ℝ × ℝ)
    (h : mechanism.outcome (Function.update splitReports i t) = mechanism.outcome splitReports) :
    rochetAuction.payment i splitReports ≤
      ownValue i t (mechanism.outcome splitReports) -
        ownValue i t (mechanism.outcome (Function.update splitReports i (0, 0))) := by
  have hsame : rochetAuction.outcome (Function.update splitReports i t) =
      rochetAuction.outcome (Function.update splitReports i (splitReports i)) := by
    simpa only [rochetAuction, outcome_rochet, Function.update_eq_self] using h
  have hpay : rochetAuction.payment i (Function.update splitReports i t) =
      rochetAuction.payment i splitReports := by
    simpa only [Function.update_eq_self] using
      isDSIC_rochetAuction.payment_eq_of_outcome_eq i splitReports hsame
  have hcyclic :=
    sliceCyclicallyMonotone_of_isTotalValueMaximizingOn (v := ownValue) isTotalValueMaximizingOn
  have hbound :=
    (payment_rochet_bounds hcyclic (fun _ ↦ (0, 0)) (Function.update splitReports i t) i).2
  change rochetAuction.payment i (Function.update splitReports i t) ≤ _ at hbound
  simpa only [hpay, Function.update_self, misreportLoss, Function.update_idem, h] using hbound

private theorem split_payment_zero_le :
    rochetAuction.payment 0 splitReports ≤ 1 := by
  have h : mechanism.outcome (Function.update splitReports 0 (1, 0)) =
      mechanism.outcome splitReports := by
    rw [split_outcome]
    funext i g
    fin_cases i <;> fin_cases g <;>
      norm_num [mechanism, share, coordinate, splitReports, Function.update]
  refine (split_payment_le_loss 0 (1, 0) h).trans_eq ?_
  rw [split_outcome]
  norm_num [ownValue, environment, coordinate, Fin.sum_univ_succ,
    mechanism, share, splitReports, Function.update]

private theorem split_payment_one_le_of_lt (b : ℝ) (hb : 1 < b) :
    rochetAuction.payment 1 splitReports ≤ b := by
  have hb₀ : 0 ≤ b := (by norm_num : (0 : ℝ) ≤ 1).trans hb.le
  have h : mechanism.outcome (Function.update splitReports 1 (0, b)) =
      mechanism.outcome splitReports := by
    rw [split_outcome]
    funext i g
    fin_cases i <;> fin_cases g <;>
      norm_num [mechanism, share, coordinate, splitReports, Function.update, hb₀, not_le_of_gt hb]
  refine (split_payment_le_loss 1 (0, b) h).trans_eq ?_
  rw [split_outcome]
  norm_num [ownValue, environment, coordinate, Fin.sum_univ_succ,
    mechanism, share, splitReports, Function.update]

/-- Each bidder pays one in the zero-anchored Rochet mechanism at the split reports. -/
theorem split_payments :
    rochetAuction.payment 0 splitReports = 1 ∧ rochetAuction.payment 1 splitReports = 1 := by
  obtain ⟨hp₀, hp₁, _⟩ := TwoGoodPivot.split_payments
  constructor
  · refine le_antisymm split_payment_zero_le ?_
    simpa only [hp₀] using pivot_payment_le_rochet 0 splitReports
  · apply le_antisymm
    · apply le_of_not_gt
      intro h
      obtain ⟨b, hb, hbelow⟩ := exists_between h
      exact (not_le_of_gt hbelow) (split_payment_one_le_of_lt b hb)
    · simpa only [hp₁] using pivot_payment_le_rochet 1 splitReports

end MathEconLib.Examples.Mechanism.TwoGoodRochet
