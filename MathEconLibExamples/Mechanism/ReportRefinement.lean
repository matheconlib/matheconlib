/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Mechanism.ReportRefinement
public import MathEconLibExamples.Mechanism.SecondPricePivot
public import MathEconLib.Mechanism.Core.Comap
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# The value of observing one's own value before bidding

Restrict the native two-bidder Clarke pivot example to finite Boolean reports.
Bidder zero has value zero or two with equal probability; bidder one's value and
bid are always one. Before observing her type, every constant report yields
expected utility zero. A report revealing the true type yields one half.

This is a restricted version of the native second-price mechanism, not a separate
auction implementation or a claim about revenue or strategic information effects.
-/

@[expose] public section

namespace MathEconLib.Examples.Mechanism.ReportRefinement

open MathEconLib.Mechanism
open MathEconLib.Mechanism.DirectMechanism.ReportRefinement
open MathEconLib.Probability
open scoped NNReal

/-- Two reports for bidder zero; bidder one's two messages both stand for value one. -/
def bid (j : Fin 2) (b : Bool) : ℝ≥0 :=
  if j = 0 then (if b then 2 else 0) else 1

/-- Restrict the native value environment to finite reports. -/
def finiteEnvironment : QuasilinearEnvironment (Fin 2) (fun _ ↦ Bool) (Fin 2) where
  value j θ o := SecondPricePivot.environment.value j (fun k ↦ bid k (θ k)) o

/-- Use the actual native second-price pivot mechanism at the finite embedded bids. -/
noncomputable def finiteAuction : DirectMechanism (Fin 2) (fun _ ↦ Bool) (Fin 2) :=
  SecondPricePivot.auction.comap bid

private theorem bid_update (r : Fin 2 → Bool) (j : Fin 2) (b : Bool) :
    (fun k ↦ bid k (Function.update r j b k)) =
      Function.update (fun k ↦ bid k (r k)) j (bid j b) := by
  funext k
  by_cases h : k = j
  · subst k
    simp
  · simp [Function.update_of_ne h]

/-- Native DSIC transports along the finite bid embedding; this is not a new auction proof. -/
theorem finiteAuction_dsic : DirectMechanism.IsDSIC finiteEnvironment finiteAuction := by
  intro j θ r
  have h := SecondPricePivot.isDSIC j (fun k ↦ bid k (θ k)) (fun k ↦ bid k (r k))
  change SecondPricePivot.environment.utility SecondPricePivot.auction j
    (fun k ↦ bid k (θ k)) (fun k ↦ bid k (r k)) ≤
      SecondPricePivot.environment.utility SecondPricePivot.auction j
        (fun k ↦ bid k (θ k)) (fun k ↦ bid k (Function.update r j (θ j) k))
  rw [bid_update]
  exact h

/-- Only bidder zero's true type is uncertain. -/
def trueProfile (ω : Bool) (j : Fin 2) : Bool := if j = 0 then ω else false

/-- Bidder one's reported value is one independently of the state. -/
def baseReports (_ω : Bool) (_j : Fin 2) : Bool := false

/-- The utility table of the actual restricted Vickrey mechanism. A high report wins at price
one, while a low report loses. -/
theorem utility_table (ω b : Bool) :
    reportUtility finiteEnvironment finiteAuction 0 trueProfile baseReports ω b =
      if b then (if ω then 1 else -1) else 0 := by
  unfold reportUtility
  rw [QuasilinearEnvironment.utility_eq_value_sub_payment]
  simp only [finiteAuction, Mechanism.outcome_comap, Mechanism.payment_comap,
    SecondPricePivot.payment]
  cases ω <;> cases b <;>
    norm_num [finiteEnvironment, trueProfile, baseReports, bid, SecondPricePivot.environment,
      SecondPricePivot.auction, DirectMechanism.Quasilinear.clarkePivot,
      DirectMechanism.Quasilinear.groves, SecondPricePivot.winner, SecondPricePivot.other]

/-- Every coarse (constant) report earns expected utility zero. -/
theorem coarse_value (π : Unit → Bool) :
    policyValue finiteEnvironment finiteAuction 0 trueProfile baseReports
      (FinDist.uniform : FinDist Bool) (fun _ ↦ ()) π = 0 := by
  unfold policyValue
  simp only [FinDist.expect_eq_sum, FinDist.uniform_pmf, smul_eq_mul, Fintype.sum_bool,
    utility_table]
  cases h : π () <;> norm_num [h]

/-- Even the constant low-report policy is an optimal coarse policy. -/
theorem coarse_optimal :
    IsMaxOn (policyValue finiteEnvironment finiteAuction 0 trueProfile baseReports
      (FinDist.uniform : FinDist Bool) (fun _ ↦ ())) Set.univ (fun _ ↦ false) := by
  rw [isMaxOn_iff]
  intro π _
  rw [coarse_value, coarse_value]

/-- A fine signal revealing true type induces truthful bidding and earns one half. -/
theorem fine_value :
    policyValue finiteEnvironment finiteAuction 0 trueProfile baseReports
      (FinDist.uniform : FinDist Bool) id id = 1 / 2 := by
  unfold policyValue
  norm_num [FinDist.expect_eq_sum, FinDist.uniform_pmf, smul_eq_mul, Fintype.sum_bool,
    utility_table]

/-- The truthful fine policy attains optimal expected utility by the DSIC bridge. -/
theorem fine_optimal :
    IsMaxOn (policyValue finiteEnvironment finiteAuction 0 trueProfile baseReports
      (FinDist.uniform : FinDist Bool) id) Set.univ id := by
  apply truthful_optimal finiteEnvironment finiteAuction 0 trueProfile baseReports
    (FinDist.uniform : FinDist Bool) finiteAuction_dsic
  intro ω
  simp [trueProfile]

/-- The high-value cell supplies the exact positive weighted gain over always reporting low. -/
theorem high_cell_gain :
    cellGain finiteEnvironment finiteAuction 0 trueProfile baseReports
      (FinDist.uniform : FinDist Bool) id (fun _ ↦ false) true true = 1 / 2 := by
  unfold cellGain
  norm_num [FinDist.expect_eq_sum, FinDist.uniform_pmf, smul_eq_mul, Fintype.sum_bool,
    utility_table]

/-- Strict information value against every coarse policy, not just a selected comparison. -/
theorem strict_refinement (π : Unit → Bool) :
    policyValue finiteEnvironment finiteAuction 0 trueProfile baseReports
      (FinDist.uniform : FinDist Bool) (fun _ ↦ ()) π <
    policyValue finiteEnvironment finiteAuction 0 trueProfile baseReports
      (FinDist.uniform : FinDist Bool) id id := by
  rw [coarse_value, fine_value]
  norm_num

end MathEconLib.Examples.Mechanism.ReportRefinement
