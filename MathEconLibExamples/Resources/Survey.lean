/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# What is a geological survey worth before drilling?

A risk-neutral firm can skip drilling. If it drills, it learns the geology, pays the
drilling cost even on a dry hole, and can abandon instead of developing. The survey
only changes information. Its report law and conditional geological laws are inputs.
We compare the same prospect across drilling costs, holding development payoffs fixed.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Survey

open MathEconLib.Probability

variable {G Y : Type*} [Fintype G] [Fintype Y]
  (d : FinDist Y) (Q : Y → FinDist G) (net : G → ℝ)

/-- Expected value after drilling but before subtracting its sunk cost.
The development surplus already includes development costs. -/
def prospect (p : FinDist G) (payoff : G → ℝ) : ℝ :=
  p.expect fun g ↦ max 0 (payoff g)

/-- A report-specific drilling policy earns nothing on reports where it skips. -/
def payoff (c : ℝ) (drill : Y → Bool) : ℝ :=
  d.expect fun y ↦ if drill y then prospect (Q y) net - c else 0

/-- Optimal expected payoff after observing a report, before the survey fee. -/
def informed (c : ℝ) : ℝ :=
  d.expect fun y ↦ max 0 (prospect (Q y) net - c)

/-- Without a report the firm breaks even on drilling at this cost. -/
def threshold : ℝ := prospect (d.finMixture Q) net

/-- Maximum fee relative to choosing optimally without a survey. -/
def gain (c : ℝ) : ℝ := informed d Q net c - max 0 (threshold d Q net - c)

/-- Drilling exactly on reports that cover the cost attains the informed value. -/
theorem optimal_policy (c : ℝ) :
    payoff d Q net c (fun y ↦ decide (c ≤ prospect (Q y) net)) = informed d Q net c ∧
      ∀ a, payoff d Q net c a ≤ informed d Q net c := by
  constructor
  · unfold payoff informed
    apply congrArg d.expect
    funext y
    by_cases h : c ≤ prospect (Q y) net
    · simp [h]
    · simp [h, max_eq_left (sub_nonpos.mpr (le_of_not_ge h))]
  · intro a
    apply d.expect_mono
    intro y
    split
    · exact le_max_right _ _
    · exact le_max_left _ _

/-- Averaging conditional prospects recovers the blind break-even cost. -/
theorem threshold_eq : threshold d Q net = d.expect (fun y ↦ prospect (Q y) net) :=
  FinDist.expect_finMixture _ _ _

/-- The firm can ignore the survey and use the same action for every report. -/
theorem gain_nonneg (c : ℝ) : 0 ≤ gain d Q net c := by
  unfold gain informed
  rw [sub_nonneg, threshold_eq]
  apply max_le
  · exact d.expect_nonneg _ fun _ ↦ le_max_left _ _
  · have h := d.expect_mono (fun y ↦ prospect (Q y) net - c)
      (fun y ↦ max 0 (prospect (Q y) net - c)) (fun _ ↦ le_max_right _ _)
    rw [FinDist.expect_sub, FinDist.expect_const] at h
    exact h

private theorem twice (x : ℝ) : 2 * max 0 x = x + |x| := by
  rcases le_total 0 x with h | h
  · rw [max_eq_right h, abs_of_nonneg h]; ring
  · rw [max_eq_left h, abs_of_nonpos h]; ring

/-- The survey's value at any drilling cost is half the increase in expected
absolute distance from break-even when reports are revealed. -/
theorem gain_identity (c : ℝ) :
    2 * gain d Q net c =
      d.expect (fun y ↦ |prospect (Q y) net - c|) - |threshold d Q net - c| := by
  let f := fun y ↦ prospect (Q y) net - c
  have h : 2 * informed d Q net c = d.expect f + d.expect (fun y ↦ |f y|) := by
    have he : (2 : ℝ) • (fun y ↦ max 0 (f y)) = f + (fun y ↦ |f y|) := by
      funext y
      exact twice (f y)
    have he' := congrArg d.expect he
    rw [FinDist.expect_smul, FinDist.expect_add, smul_eq_mul] at he'
    exact he'
  have hf : d.expect f = threshold d Q net - c := by
    unfold f
    rw [FinDist.expect_sub, FinDist.expect_const, threshold_eq]
  unfold gain
  rw [mul_sub, h, hf, twice]
  unfold f
  ring

/-- The peak fee is half the mean absolute deviation of conditional prospects.
A dry hole does not generate a negative development payoff because abandonment is allowed. -/
theorem peak :
    gain d Q net (threshold d Q net) =
      d.expect (fun y ↦ |prospect (Q y) net - threshold d Q net|) / 2 := by
  have h := gain_identity d Q net (threshold d Q net)
  rw [sub_self, abs_zero, sub_zero] at h
  linarith

/-- The survey is most valuable where the uninformed firm is indifferent. -/
theorem gain_le_peak (c : ℝ) :
    gain d Q net c ≤ gain d Q net (threshold d Q net) := by
  let t := threshold d Q net
  have h := d.expect_mono (fun y ↦ |prospect (Q y) net - c|)
    (fun y ↦ |t - c| + |prospect (Q y) net - t|) (fun y ↦ by
      rw [add_comm]
      exact abs_sub_le _ _ _)
  rw [FinDist.expect_const_add] at h
  rw [peak]
  linarith only [gain_identity d Q net c, h]

/-- A survey fee can be justified at some nonnegative drilling cost exactly up to the peak. -/
theorem affordable_iff (fee : ℝ) :
    (∃ c : ℝ, 0 ≤ c ∧ fee ≤ gain d Q net c) ↔
      fee ≤ d.expect (fun y ↦ |prospect (Q y) net - threshold d Q net|) / 2 := by
  rw [← peak]
  constructor
  · rintro ⟨c, _, hc⟩
    exact hc.trans (gain_le_peak d Q net c)
  · intro h
    exact ⟨threshold d Q net, (d.finMixture Q).expect_nonneg _ (fun _ ↦ le_max_left _ _), h⟩

/-- A perfect survey distinguishes a loss-making deposit from a profitable one.
At a cost of 50 the buyer can pay 25. At 100 it will pay nothing. -/
example :
    let v : Bool → ℝ := fun g ↦ if g then 100 else -20
    gain FinDist.uniform FinDist.pure v 50 = 25 ∧ gain FinDist.uniform FinDist.pure v 100 = 0 := by
  simp only [gain, threshold_eq, informed, prospect, FinDist.expect_pure]
  norm_num [FinDist.expect_eq_sum, FinDist.uniform_pmf,
    show (Finset.univ : Finset Bool) = {true, false} by decide]

end MathEconLibExamples.Survey
