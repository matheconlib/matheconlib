/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Decision.Information
public import MathEconLib.Decision.PaidReview

/-!
# Buying the original signal after seeing a garbled report

Review reveals the fine signal before the decision. The fee is paid per reviewed
case. Action menus are finite and nonempty. Payoffs may be signed.
-/

@[expose] public section

namespace MathEconLib.Decision

open MathEconLib.Probability

variable {Θ Y Z A : Type*} [Fintype Θ] [Fintype Y] [Fintype Z] [Fintype A] [Nonempty A]
variable (π : FinDist Θ) (P : Θ → FinDist Y) (u : A → Θ → ℝ) (M : Y → FinDist Z)

/-- Joint mass summed over fine signals that can generate z. -/
noncomputable def reviewMass (z : Z) : ℝ :=
  ∑ y, (M y).pmf z * (∑ θ, π.pmf θ * (P θ).pmf y)

/-- This is the marginal probability of the observed coarse report. -/
theorem reviewMass_eq (z : Z) :
    reviewMass π P M z = ∑ θ, π.pmf θ * (FinDist.finMixture (P θ) M).pmf z := by
  simpa only [signalPayoff, mul_one, reviewMass] using
    (signalPayoff_garble π P (fun (_ : Unit) (_ : Θ) ↦ (1 : ℝ)) M z ()).symm

/-- Optimal joint payoff at a report. -/
noncomputable def reportValue (y : Y) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (signalPayoff π P u y)

/-- Gross gain from recovering the fine signal on cases with report z. -/
noncomputable def reviewLoss (z : Z) : ℝ :=
  (∑ y, (M y).pmf z * reportValue π P u y) -
    reportValue π (fun θ ↦ FinDist.finMixture (P θ) M) u z

/-- Recovering a signal never lowers gross payoff, even report by report. -/
theorem reviewLoss_nonneg (z : Z) : 0 ≤ reviewLoss π P u M z := by
  apply sub_nonneg.mpr
  apply Finset.sup'_le
  intro a _
  rw [signalPayoff_garble]
  exact Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
    (Finset.le_sup' (signalPayoff π P u y) (Finset.mem_univ a)) ((M y).nonneg z)

/-- Summing recoverable gains gives precisely the Blackwell value gap. -/
theorem sum_reviewLoss :
    ∑ z, reviewLoss π P u M z =
      decisionValue π P u - decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) u := by
  unfold reviewLoss
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, FinDist.sum_one, one_mul]
  rfl

private theorem reportValue_null (y : Y) (h : ∑ θ, π.pmf θ * (P θ).pmf y = 0) :
    reportValue π P u y = 0 := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (signalPayoff π P u y)
  exact ha.trans (signalPayoff_eq_zero_of_sum_eq_zero π P u y a h)

/-- A null output has no recoverable payoff, even with signed utilities. -/
theorem reviewLoss_null (z : Z) (h : reviewMass π P M z = 0) :
    reviewLoss π P u M z = 0 := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ mul_nonneg ((M y).nonneg z)
    (Finset.sum_nonneg fun θ _ ↦ mul_nonneg (π.nonneg θ) ((P θ).nonneg y))).mp h
  rw [reviewLoss, reportValue_null _ _ _ z ((reviewMass_eq π P M z).symm.trans h), sub_zero]
  apply Finset.sum_eq_zero
  intro y hy
  rcases mul_eq_zero.mp (hz y hy) with hM | hY
  · rw [hM, zero_mul]
  · rw [reportValue_null π P u y hY, mul_zero]

/-- Net payoff with optimal actions after either buying or declining review. -/
noncomputable def reviewedValue (fee : ℝ) (buy : Z → Bool) : ℝ :=
  ∑ z, if buy z then
    (∑ y, (M y).pmf z * reportValue π P u y) - reviewMass π P M z * fee
  else reportValue π (fun θ ↦ FinDist.finMixture (P θ) M) u z

/-- The incremental payoff is exactly the objective of the threshold problem. -/
theorem reviewedValue_sub (fee : ℝ) (buy : Z → Bool) :
    reviewedValue π P u M fee buy -
      decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) u =
    reviewGain (reviewLoss π P u M) (reviewMass π P M) fee buy := by
  rw [reviewedValue, decisionValue, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  simp only [reviewLoss, reportValue]
  split
  · exact sub_right_comm _ _ _
  · exact sub_self _

/-- Sharp upper bound with a complete characterization of the maximizing policies. -/
theorem reviewedValue_optimal (fee : ℝ) (buy : Z → Bool) :
    let L := reviewLoss π P u M
    let m := reviewMass π P M
    let gain := reviewedValue π P u M fee buy -
      decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) u
    let best := ∑ z, max (L z - m z * fee) 0
    gain ≤ best ∧ (gain = best ↔ ∀ z, if buy z then m z * fee ≤ L z else L z ≤ m z * fee) := by
  dsimp only
  rw [reviewedValue_sub, ← reviewGain_buyReview]
  exact ⟨reviewGain_le _ _ _ _, reviewGain_eq_iff _ _ _ _⟩

/-- Buying on strict gains attains the bound, including when some reports are null. -/
theorem reviewedValue_attained (fee : ℝ) :
    let L := reviewLoss π P u M
    let m := reviewMass π P M
    reviewedValue π P u M fee (buyReview L m fee) -
      decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) u =
      ∑ z, max (L z - m z * fee) 0 := by
  dsimp only
  rw [reviewedValue_sub, reviewGain_buyReview]

end MathEconLib.Decision
