/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

public import MathEconLib.ScoringRule.Affine
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Market scoring rules

A trader who replaces the incumbent report earns the difference between the new and incumbent
scores at settlement. With a fixed belief and risk-neutral utility for a single trade, a proper
score makes truthful updating optimal in expectation. Net payments along a finite path telescope
to the difference between the final and initial scores at the realized outcome.
-/

@[expose] public noncomputable section

open BigOperators MeasureTheory

namespace MathEconLib.ScoringRule

variable {Ω : Type*} [MeasurableSpace Ω] {D : Set (ProbabilityMeasure Ω)}
    (S : ScoringRule D)

/-- With incumbent report `R`, the trader earns the new reward minus the incumbent reward. -/
def marketUpdate (R : D) : ScoringRule D := S.affine 1 (fun y ↦ -S R y)

/-- Settlement payment to the trader who updates from `R` to `Q` when `y` occurs. -/
@[simp] theorem marketUpdate_apply (R Q : D) (y : Ω) :
    S.marketUpdate R Q y = S Q y - S R y := by
  simp [marketUpdate, sub_eq_add_neg]

/-- Leaving the incumbent report in place pays zero at every outcome. -/
@[simp] theorem marketUpdate_self (R : D) (y : Ω) : S.marketUpdate R R y = 0 := by
  simp

/-- Integrable scores give integrable update payments for each belief and new report. -/
theorem hasIntegrableScores_marketUpdate (hS : S.HasIntegrableScores) (R : D) :
    (S.marketUpdate R).HasIntegrableScores :=
  S.hasIntegrableScores_affine 1 _ hS (fun P ↦ (hS P R).neg)

/-- With belief `P`, expected payment is the change in expected reward under the same law. -/
theorem expectedScore_marketUpdate (hS : S.HasIntegrableScores) (P R Q : D) :
    (S.marketUpdate R).expectedScore P Q = S.expectedScore P Q - S.expectedScore P R := by
  rw [marketUpdate, S.expectedScore_affine 1 (fun y ↦ -S R y) hS (fun P' ↦ (hS P' R).neg) P Q,
    one_mul, integral_neg, sub_eq_add_neg]
  rfl

/-- Expected payment equals the reduction in regret under the trader's belief. -/
theorem expectedScore_marketUpdate_eq_regret_sub (hS : S.HasIntegrableScores) (P R Q : D) :
    (S.marketUpdate R).expectedScore P Q = S.regret P R - S.regret P Q := by
  simpa only [regret, sub_sub_sub_cancel_left] using S.expectedScore_marketUpdate hS P R Q

/-- A truthful update earns the incumbent report's regret in expectation. -/
theorem truthfulScore_marketUpdate (hS : S.HasIntegrableScores) (P R : D) :
    (S.marketUpdate R).truthfulScore P = S.regret P R := by
  rw [truthfulScore, S.expectedScore_marketUpdate_eq_regret_sub hS, regret_self, sub_zero]

/-- For a proper score, reporting one's belief maximizes the expected payment of a single update. -/
theorem IsProper.marketUpdate {S : ScoringRule D} (hS : S.IsProper) (R : D) :
    (S.marketUpdate R).IsProper :=
  hS.affine 1 _ zero_lt_one (fun P ↦ (hS.integrable P R).neg)

/-- For a strictly proper score, truthful reporting uniquely maximizes expected update payment. -/
theorem IsStrictlyProper.marketUpdate {S : ScoringRule D} (hS : S.IsStrictlyProper) (R : D) :
    (S.marketUpdate R).IsStrictlyProper :=
  hS.affine 1 _ zero_lt_one (fun P ↦ (hS.toIsProper.integrable P R).neg)

/-- A truthful update under a proper score earns a nonnegative payment in expectation. -/
theorem IsProper.truthfulScore_marketUpdate_nonneg {S : ScoringRule D} (hS : S.IsProper)
    (P R : D) : 0 ≤ (S.marketUpdate R).truthfulScore P := by
  rw [S.truthfulScore_marketUpdate hS.integrable]
  exact hS.regret_nonneg P R

/-- At a realized outcome `y`, net settlement along a path of `n` updates equals the score
difference between the final and initial reports. For `n = 0` the net payment is zero. -/
theorem sum_marketUpdate {n : ℕ} (q : Fin (n + 1) → D) (y : Ω) :
    (∑ i : Fin n, S.marketUpdate (q i.castSucc) (q i.succ) y) =
      S (q (Fin.last n)) y - S (q 0) y := by
  simp only [marketUpdate_apply]
  cases n with
  | zero => simp
  | succ n =>
    have h := Fin.sum_Iic_sub (Fin.last n) (fun i ↦ S (q i) y)
    rw [show Finset.Iic (Fin.last n) = Finset.univ from Finset.Iic_top] at h
    simpa only [Fin.succ_last] using h

/-- An upper bound `B` for the score of every report at `y` gives a net settlement bound
equal to `B` minus the initial reward at `y`. -/
theorem sum_marketUpdate_le {n : ℕ} (q : Fin (n + 1) → D) (y : Ω) {B : ℝ}
    (hB : ∀ Q : D, S Q y ≤ B) :
    (∑ i : Fin n, S.marketUpdate (q i.castSucc) (q i.succ) y) ≤ B - S (q 0) y := by
  rw [S.sum_marketUpdate q y]
  exact sub_le_sub_right (hB (q (Fin.last n))) _

/-- A constant bound on the outcome-wise subsidy gives a uniform bound on net settlement. -/
theorem sum_marketUpdate_le_of_bound {n : ℕ} (q : Fin (n + 1) → D) {B : Ω → ℝ} {K : ℝ}
    (hB : ∀ Q : D, ∀ y, S Q y ≤ B y) (hK : ∀ y, B y - S (q 0) y ≤ K) (y : Ω) :
    (∑ i : Fin n, S.marketUpdate (q i.castSucc) (q i.succ) y) ≤ K :=
  (S.sum_marketUpdate_le q y (fun Q ↦ hB Q y)).trans (hK y)

end MathEconLib.ScoringRule
