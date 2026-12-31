/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.Mechanism.SecondPricePivot
public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Public information in the two-bidder second-price auction

A coherent finite Bayesian experiment is a report law together with conditional
state laws; its prior is their native FinDist mixture. With risk neutrality and
only common public information, bids are conditional expected valuations.
The existing SecondPricePivot mechanism therefore chooses the higher posterior
mean and charges the lower. Refinement weakly increases expected welfare and
reduces seller revenue by exactly the same amount, since the sum of means is
preserved. This is a two-bidder identity, not general revenue monotonicity or
truthfulness under additional private information.

Vickrey (1961), DOI 10.1111/j.1540-6261.1961.tb02789.x; Blackwell
(1953), DOI 10.1214/aoms/1177729032. Uses Arthur Freitas Ramos's native
SecondPricePivot example without modifying it.
-/

namespace MathEconLib.Examples.Mechanism.PublicReportAuction

open MathEconLib.Probability
open MathEconLib.Mechanism
open scoped NNReal
open SecondPricePivot

variable {S R C : Type*} [Fintype S] [Fintype R] [Fintype C]

@[expose] public section

/-- A bidder's report-contingent risk-neutral bid. -/
noncomputable def bids (d : FinDist S) (v : S → Fin 2 → ℝ≥0) : Fin 2 → ℝ≥0 :=
  fun i ↦ ⟨d.expect (fun s ↦ (v s i : ℝ)),
    d.expect_nonneg _ (fun s ↦ (v s i).property)⟩

noncomputable def welfare (d : FinDist S) (v : S → Fin 2 → ℝ≥0) : ℝ :=
  environment.totalValue (bids d v) (winner (bids d v))

noncomputable def revenue (d : FinDist S) (v : S → Fin 2 → ℝ≥0) : ℝ :=
  auction.revenue (bids d v)

/-- Actual expected valuation of the selected recipient. -/
theorem welfare_eq_expected_value (d : FinDist S) (v : S → Fin 2 → ℝ≥0) :
    welfare d v = d.expect (fun s ↦ (v s (winner (bids d v)) : ℝ)) := by
  rw [welfare, totalValue_eq]; rfl

theorem winner_value_eq_max (r : Fin 2 → ℝ≥0) :
    environment.totalValue r (winner r) = max (r 0 : ℝ) (r 1 : ℝ) := by
  rw [totalValue_eq]
  by_cases h : r 1 ≤ r 0
  · rw [winner, ite_eq_left h, max_eq_left (show (r 1 : ℝ) ≤ (r 0 : ℝ) from h)]
  · have h' : (r 0 : ℝ) ≤ (r 1 : ℝ) := le_of_lt (lt_of_not_ge h)
    rw [winner, ite_eq_right h, max_eq_right h']

theorem seller_revenue_eq_min (r : Fin 2 → ℝ≥0) :
    auction.revenue r = min (r 0 : ℝ) (r 1 : ℝ) := by
  simp only [MathEconLib.Mechanism.revenue_eq_sum_payment, Fin.sum_univ_succ,
    SecondPricePivot.payment]
  by_cases h : r 1 ≤ r 0
  · rw [min_eq_right (show (r 1 : ℝ) ≤ (r 0 : ℝ) from h)]
    simp [winner, h, other]
  · have h' : (r 0 : ℝ) ≤ (r 1 : ℝ) := le_of_lt (lt_of_not_ge h)
    rw [min_eq_left h']
    simp [winner, h, other]

theorem welfare_revenue_sum (d : FinDist S) (v : S → Fin 2 → ℝ≥0) :
    welfare d v + revenue d v =
      d.expect (fun s ↦ ((v s 0 : ℝ) + (v s 1 : ℝ))) := by
  rw [welfare, revenue, winner_value_eq_max, seller_revenue_eq_min]
  change max (d.expect (fun s ↦ (v s 0 : ℝ))) (d.expect (fun s ↦ (v s 1 : ℝ))) +
    min (d.expect (fun s ↦ (v s 0 : ℝ))) (d.expect (fun s ↦ (v s 1 : ℝ))) = _
  change _ = d.expect ((fun s ↦ (v s 0 : ℝ)) + fun s ↦ (v s 1 : ℝ))
  rw [FinDist.expect_add]
  by_cases h : d.expect (fun s ↦ (v s 0 : ℝ)) ≤ d.expect (fun s ↦ (v s 1 : ℝ))
  · rw [max_eq_right h, min_eq_left h, add_comm]
  · have h' := le_of_lt (lt_of_not_ge h)
    rw [max_eq_left h', min_eq_right h']

/-- A coherent public experiment cannot reduce allocative welfare. -/
theorem welfare_le_refinement (p : FinDist R) (K : R → FinDist S)
    (v : S → Fin 2 → ℝ≥0) :
    welfare (FinDist.finMixture p K) v ≤ p.expect (fun r ↦ welfare (K r) v) := by
  rw [welfare_eq_expected_value, FinDist.expect_finMixture]
  apply p.expect_mono
  intro r
  rw [welfare, winner_value_eq_max]
  let i := winner (bids (FinDist.finMixture p K) v)
  change (K r).expect (fun s ↦ (v s i : ℝ)) ≤
    max ((bids (K r) v 0 : ℝ)) ((bids (K r) v 1 : ℝ))
  have hi : i = 0 ∨ i = 1 := by
    unfold i
    unfold winner
    split <;> simp
  rcases hi with h | h
  · rw [h]
    exact le_max_left _ _
  · rw [h]
    exact le_max_right _ _

/-- Exact conservation: every gain in welfare is an equal reduction in revenue. -/
theorem revenue_loss_eq_welfare_gain (p : FinDist R) (K : R → FinDist S)
    (v : S → Fin 2 → ℝ≥0) :
    revenue (FinDist.finMixture p K) v - p.expect (fun r ↦ revenue (K r) v) =
      p.expect (fun r ↦ welfare (K r) v) - welfare (FinDist.finMixture p K) v := by
  have h := welfare_revenue_sum (FinDist.finMixture p K) v
  rw [FinDist.expect_finMixture] at h
  simp_rw [← welfare_revenue_sum _ v] at h
  change _ = p.expect ((fun r ↦ welfare (K r) v) + fun r ↦ revenue (K r) v) at h
  rw [FinDist.expect_add] at h
  linarith only [h]

theorem revenue_refinement_le (p : FinDist R) (K : R → FinDist S)
    (v : S → Fin 2 → ℝ≥0) :
    p.expect (fun r ↦ revenue (K r) v) ≤ revenue (FinDist.finMixture p K) v := by
  have h := revenue_loss_eq_welfare_gain p K v
  have hw := welfare_le_refinement p K v
  linarith only [h, hw]

/-- Multiple coarse labels: each has its own conditional law of fine reports. -/
theorem nested_refinement (q : FinDist C) (L : C → FinDist R) (K : R → FinDist S)
    (v : S → Fin 2 → ℝ≥0) :
    q.expect (fun c ↦ welfare (FinDist.finMixture (L c) K) v) ≤
      q.expect (fun c ↦ (L c).expect (fun r ↦ welfare (K r) v)) ∧
    q.expect (fun c ↦ revenue (FinDist.finMixture (L c) K) v) -
      q.expect (fun c ↦ (L c).expect (fun r ↦ revenue (K r) v)) =
    q.expect (fun c ↦ (L c).expect (fun r ↦ welfare (K r) v)) -
      q.expect (fun c ↦ welfare (FinDist.finMixture (L c) K) v) := by
  constructor
  · exact q.expect_mono _ _ (fun c ↦ welfare_le_refinement (L c) K v)
  · rw [← FinDist.expect_sub, ← FinDist.expect_sub]
    exact congrArg (fun f : C → ℝ ↦ q.expect f)
      (funext fun c ↦ revenue_loss_eq_welfare_gain (L c) K v)

end

end MathEconLib.Examples.Mechanism.PublicReportAuction
