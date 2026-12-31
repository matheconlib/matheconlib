/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.Mechanism.PublicReportAuction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

/-!
# Public-report auction regression controls

Two complementary valuations realize the strict welfare/revenue tradeoff.
A three-bidder example rejects extending the two-bidder conservation identity.
-/

namespace MathEconLibTest.PublicReportAuction

open MathEconLib.Probability
open MathEconLib.Examples.Mechanism.PublicReportAuction
open scoped NNReal

public section

def valuation (s i : Fin 2) : ℝ≥0 := if s = i then 10 else 0

noncomputable def weights : FinDist (Fin 2) := FinDist.uniform

noncomputable def reportLaw (s : Fin 2) : FinDist (Fin 2) := FinDist.pure s

theorem coarse_bid (i : Fin 2) :
    (bids (FinDist.finMixture weights reportLaw) valuation i : ℝ) = 5 := by
  change (FinDist.finMixture weights reportLaw).expect (fun s ↦ (valuation s i : ℝ)) = 5
  rw [FinDist.expect_finMixture]
  simp_rw [reportLaw, FinDist.expect_pure]
  rw [weights, FinDist.expect_eq_sum]
  simp only [FinDist.uniform_pmf, Fintype.card_fin, smul_eq_mul, Fin.sum_univ_succ]
  fin_cases i <;> norm_num [valuation]

theorem fine_bid (s i : Fin 2) :
    (bids (reportLaw s) valuation i : ℝ) = (valuation s i : ℝ) := by
  change (FinDist.pure s).expect (fun x ↦ (valuation x i : ℝ)) = _
  rw [FinDist.expect_pure]

theorem coarse_values :
    welfare (FinDist.finMixture weights reportLaw) valuation = 5 ∧
      revenue (FinDist.finMixture weights reportLaw) valuation = 5 := by
  rw [welfare, revenue, winner_value_eq_max, seller_revenue_eq_min]
  simp [coarse_bid]

theorem fine_values (s : Fin 2) :
    welfare (reportLaw s) valuation = 10 ∧ revenue (reportLaw s) valuation = 0 := by
  rw [welfare, revenue, winner_value_eq_max, seller_revenue_eq_min]
  simp only [fine_bid]
  fin_cases s <;> norm_num [valuation]

theorem strict_information_tradeoff :
    weights.expect (fun s ↦ welfare (reportLaw s) valuation) = 10 ∧
      weights.expect (fun s ↦ revenue (reportLaw s) valuation) = 0 := by
  have hw : (fun s ↦ welfare (reportLaw s) valuation) = fun _ ↦ (10 : ℝ) :=
    funext fun s ↦ (fine_values s).1
  have hr : (fun s ↦ revenue (reportLaw s) valuation) = fun _ ↦ (0 : ℝ) :=
    funext fun s ↦ (fine_values s).2
  simp [hw, hr, FinDist.expect_const]

/-- Second-highest among three nonnegative bids (median). -/
def secondThree (x y z : ℝ) : ℝ := max (min x y) (max (min x z) (min y z))

/-- Two equally likely states: (0,10,10) and (10,0,10). Both fine reports
have second price 10, while the coarse means (5,5,10) have second price 5.
The two-bidder conservation law therefore cannot be generalized to three. -/
theorem three_bidder_revenue_reversal :
    secondThree 5 5 10 = 5 ∧ (secondThree 0 10 10 + secondThree 10 0 10) / 2 = 10 ∧
      max 5 (max 5 (10 : ℝ)) = 10 ∧
      (max 0 (max 10 (10 : ℝ)) + max 10 (max 0 (10 : ℝ))) / 2 = 10 := by
  norm_num [secondThree, max_def, min_def]

end
end MathEconLibTest.PublicReportAuction
