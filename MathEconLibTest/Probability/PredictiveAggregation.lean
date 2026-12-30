/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.PredictiveAggregation
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-! # Fixed-start versus all-start predictive aggregation

A visible zero may mean a safe fine state or a hidden pending switch.
The safe state stays forever; the pending state moves to visible one.
A single safe initial law is represented by an identity quotient at
every horizon, although arbitrary hidden initializations have next-report
TV discrepancy one. This is stronger than a mere one-step weak-start test.
-/

@[expose] public section
open BigOperators MathEconLib.Probability MathEconLib.Probability.FinDist

namespace MathEconLibTest.PredictiveAggregation

def report : Option Bool → Bool
  | some true => true
  | _ => false

noncomputable def fine : Option Bool → FinDist (Option Bool)
  | none => FinDist.pure none
  | some _ => FinDist.pure (some true)

noncomputable def identityReport : Bool → FinDist Bool := FinDist.pure

/-- Starting at the safe visible-zero state, every future coarse marginal
agrees with the identity report chain. -/
theorem fixed_start_all_horizons (n : ℕ) :
    (((fun μ : FinDist (Option Bool) ↦ μ.finMixture fine)^[n])
      (FinDist.pure none)).map report =
      ((fun ν : FinDist Bool ↦ ν.finMixture identityReport)^[n]) (FinDist.pure false) := by
  have hf (m : ℕ) : ((fun μ : FinDist (Option Bool) ↦ μ.finMixture fine)^[m])
      (FinDist.pure none) = FinDist.pure none := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [finMixture_pure_left, fine]
  have hc (m : ℕ) : ((fun ν : FinDist Bool ↦ ν.finMixture identityReport)^[m])
      (FinDist.pure false) = FinDist.pure false := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [finMixture_pure_left, identityReport]
  simp only [hf, hc, map_eq_finMixture, finMixture_pure_left, report]

/-- Hidden states with the same visible report have exactly the largest
possible TV gap at the next step. -/
theorem hidden_gap_one :
    report none = report (some false) ∧
      ((fine none).map report).tv ((fine (some false)).map report) = 1 := by
  constructor
  · rfl
  · have h0 : (fine none).map report = FinDist.pure false := by
      change (FinDist.pure none).map report = FinDist.pure false
      simp only [map_eq_finMixture, finMixture_pure_left, report]
    have h1 : (fine (some false)).map report = FinDist.pure true := by
      change (FinDist.pure (some true)).map report = FinDist.pure true
      simp only [map_eq_finMixture, finMixture_pure_left, report]
    rw [h0,h1]
    norm_num [tv, Fintype.sum_bool, FinDist.pure_pmf]

/-- Fixed-start success cannot certify equality of all next-report predictions.
This invokes the actual sharp TV criterion, not an alternative quotient API. -/
theorem no_all_start_prediction :
    ¬ ∀ μ ν : FinDist (Option Bool), μ.map report = ν.map report →
      (μ.finMixture fine).map report = (ν.finMixture fine).map report := by
  intro h
  have htv (μ ν : FinDist (Option Bool)) (he : μ.map report = ν.map report) :
      ((μ.finMixture fine).map report).tv ((ν.finMixture fine).map report) ≤ 0 := by
    rw [h μ ν he]
    simp [tv]
  have hp := (same_report_predictive_defect_iff report fine 0).1 htv
    none (some false) hidden_gap_one.1
  rw [hidden_gap_one.2] at hp
  norm_num at hp

end MathEconLibTest.PredictiveAggregation
