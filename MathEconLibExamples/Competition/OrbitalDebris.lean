/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Competition.Pigou

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pricing new orbital debris in a single shell

Each operator chooses a continuous nonnegative amount of residual debris exposure.
Its private benefit from avoiding abatement is quadratic with unit curvature.
The inherited stock and new exposure use the same units. Only incremental damage
enters welfare, and fee receipts are transfers. The rate is fixed during deviations.

This static example abstracts from decay, feedback over time and physical collision
probabilities. The fee is per unit of exposure. Converting it to a launch charge
would require a mission-specific exposure coefficient.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Competition.OrbitalDebris

open MathEconLib.Competition.Pigou

variable {I : Type*} (a : I → ℝ) (stock k : ℝ)

/-- Operator-specific initial benefits and incremental damage above inherited exposure. -/
def shell : Problem I where
  benefit i x := a i * x - x ^ 2 / 2
  damage t := k * ((stock + t) ^ 2 - stock ^ 2) / 2

/-- Exposure left by each operator at a posted rate. -/
def exposure (r : ℝ) (i : I) : ℝ := max 0 (a i - r)

/-- The posted rate stays fixed when the operator compares alternative exposure levels. -/
theorem response (r : ℝ) : (shell a stock k).IsTaxResponse r (exposure a r) := by
  refine Problem.isTaxResponse_iff.2 fun i ↦ ⟨le_max_left _ _, ?_⟩
  intro x hx
  change 0 ≤ x at hx
  simp only [shell, exposure, Set.mem_ofPred_eq]
  rcases le_total 0 (a i - r) with h | h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (x - (a i - r))]
  · rw [max_eq_left h]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h hx]

/-- The support gap is exactly half the damage curvature times the squared change. -/
theorem support_gap (s t : ℝ) :
    (shell a stock k).damage t -
      ((shell a stock k).damage s + k * (stock + s) * (t - s)) =
        k * (t - s) ^ 2 / 2 := by
  simp only [shell]
  ring

variable [Fintype I]

/-- Marginal damage after all operators respond to the quoted rate. -/
def marginal (r : ℝ) : ℝ := k * (stock + ∑ i, exposure a r i)

/-- A higher rate weakly reduces the marginal damage it induces. -/
theorem marginal_antitone (hk : 0 ≤ k) : Antitone (marginal a stock k) := by
  intro r t h
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (Finset.sum_le_sum fun i _ ↦ max_le_max le_rfl (sub_le_sub_left h (a i))) _) hk

/-- There is a unique self-consistent rate, even when some operators fully abate.
The interval from zero to marginal damage without a fee brackets the solution. -/
theorem existsUnique_rate (hs : 0 ≤ stock) (hk : 0 ≤ k) :
    ∃! r : ℝ, marginal a stock k r = r := by
  let m := marginal a stock k
  have hm : Antitone m := marginal_antitone a stock k hk
  have h0 : 0 ≤ m 0 := mul_nonneg hk (add_nonneg hs
    (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _))
  have hc : Continuous m := continuous_const.mul (continuous_const.add
    (continuous_finsetSum _ fun i _ ↦ continuous_const.max (continuous_const.sub continuous_id)))
  obtain ⟨r, _, hr⟩ := intermediate_value_Icc h0 (continuous_id.sub hc).continuousOn
    (show (0 : ℝ) ∈ Set.Icc (0 - m 0) (m 0 - m (m 0)) from
      ⟨sub_nonpos.mpr h0, sub_nonneg.mpr (hm h0)⟩)
  have he : m r = r := (sub_eq_zero.mp hr).symm
  refine ⟨r, he, fun t (ht : m t = t) ↦ ?_⟩
  rcases le_total t r with h | h
  · exact le_antisymm h (by simpa only [he, ht] using hm h)
  · exact le_antisymm (by simpa only [he, ht] using hm h) h

/-- Pigou's supporting-charge theorem gives feasibility and optimality against every
nonnegative exposure profile, including asymmetric deviations. -/
theorem efficient (hk : 0 ≤ k) {r : ℝ} (hr : marginal a stock k r = r) :
    exposure a r ∈ (shell a stock k).welfareMaximizers := by
  apply Problem.mem_welfareMaximizers_of_isTaxResponse (response a stock k r)
  apply Problem.supportsDamageAt_iff.2
  intro t _
  have h := support_gap a stock k (∑ i, exposure a r i) t
  unfold marginal at hr
  rw [hr] at h
  linarith [mul_nonneg hk (sq_nonneg (t - ∑ i, exposure a r i))]

/-- Extra inherited exposure raises the fee by at most its direct marginal effect.
Operators can offset some of the increase by abating more. -/
theorem rate_change (hk : 0 ≤ k) {s r t : ℝ} (hs : stock ≤ s)
    (hr : marginal a stock k r = r) (ht : marginal a s k t = t) :
    0 ≤ t - r ∧ t - r ≤ k * (s - stock) := by
  have shift : marginal a stock k t + k * (s - stock) = t := by
    unfold marginal at ht ⊢
    linarith
  have hm := marginal_antitone a stock k hk
  have hrt : r ≤ t := by
    by_contra! h
    linarith [hm h.le, mul_nonneg hk (sub_nonneg.mpr hs)]
  exact ⟨sub_nonneg.mpr hrt, by linarith [hm hrt]⟩

/-- Two operators with different benefits from leaving debris in orbit. -/
def values (i : Fin 2) : ℝ := if i = 0 then 5 else 2

/-- One unit of inherited exposure moves the rate from 5/2 to 3. The second
operator fully abates. Using the clean-shell fee costs exactly 1/4 in welfare. -/
theorem legacy_loss :
    marginal values 0 1 (5 / 2) = 5 / 2 ∧
    marginal values 1 1 3 = 3 ∧ exposure values 3 1 = 0 ∧
    exposure values 3 ∈ (shell values 1 1).welfareMaximizers ∧
    (shell values 1 1).welfare (exposure values 3) -
      (shell values 1 1).welfare (exposure values (5 / 2)) = 1 / 4 := by
  have hr : marginal values 1 1 3 = 3 := by
    norm_num [marginal, Fin.sum_univ_two, exposure, values]
  refine ⟨?_, hr, ?_, efficient values 1 1 (by norm_num) hr, ?_⟩
  · norm_num [marginal, Fin.sum_univ_two, exposure, values]
  · norm_num [exposure, values]
  · norm_num [Problem.welfare, Problem.toProblem,
      MathEconLib.Competition.SupportingPrice.Problem.welfare,
      MathEconLib.Competition.SupportingPrice.Problem.totalBenefit,
      MathEconLib.Competition.SupportingPrice.Problem.aggregate,
      Fin.sum_univ_two, shell, exposure, values]

end MathEconLibExamples.Competition.OrbitalDebris
