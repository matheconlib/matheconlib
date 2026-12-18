/-
Copyright (c) 2026 Robert Kirkby, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby, Bo Cowgill
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Finite decision value and Blackwell garbling

A decision maker chooses an action after observing the report of a finite experiment.
The value is the sum of the maximum joint-weighted payoff at each report.
This expression accommodates reports with zero probability and signed payoffs.
An optimal deterministic response rule attains the value. Garbling weakly reduces it,
so an experiment's value lies between the values of blind choice and perfect information.

## References

* David Blackwell (1953), *Equivalent Comparisons of Experiments*,
  [DOI: 10.1214/aoms/1177729032](https://doi.org/10.1214/aoms/1177729032).
* Adapted to `FinDist` from Robert Kirkby's
  [finite forward development](https://github.com/LeanEconomics/DynamicProgramming/blob/0d9ef27d23dede6661b9ffeb71d653cf37a426cc/Extensions/ValueOfInformation/ValueOfInformation/Blackwell.lean).
-/

@[expose] public section

open scoped BigOperators

namespace MathEconLib.Decision

open MathEconLib.Probability

variable {Θ Y Z A : Type*} [Fintype Θ] [Fintype Y]

/-- The payoff contribution of choosing an action at a report, weighted by the joint law. -/
noncomputable def signalPayoff (π : FinDist Θ) (P : Θ → FinDist Y) (u : A → Θ → ℝ)
    (y : Y) (a : A) : ℝ :=
  ∑ θ, π.pmf θ * (P θ).pmf y * u a θ

/-- The expected payoff of a rule that chooses an action as a function of the report. -/
noncomputable def rulePayoff (π : FinDist Θ) (P : Θ → FinDist Y) (u : A → Θ → ℝ)
    (rule : Y → A) : ℝ :=
  π.expect fun θ ↦ (P θ).expect fun y ↦ u (rule y) θ

/-- A rule's expected payoff is the sum of its joint-weighted contributions across reports. -/
theorem rulePayoff_eq_sum (π : FinDist Θ) (P : Θ → FinDist Y) (u : A → Θ → ℝ)
    (rule : Y → A) :
    rulePayoff π P u rule = ∑ y, signalPayoff π P u y (rule y) := by
  simp only [rulePayoff, FinDist.expect_eq_sum, smul_eq_mul, signalPayoff]
  simp_rw [Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- A report of zero marginal probability contributes zero payoff for every action. -/
theorem signalPayoff_eq_zero_of_sum_eq_zero (π : FinDist Θ) (P : Θ → FinDist Y)
    (u : A → Θ → ℝ) (y : Y) (a : A) (h : ∑ θ, π.pmf θ * (P θ).pmf y = 0) :
    signalPayoff π P u y a = 0 := by
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun θ _ ↦
    mul_nonneg (π.nonneg θ) ((P θ).nonneg y)).mp h
  exact Finset.sum_eq_zero fun θ hθ ↦ by rw [hzero θ hθ, zero_mul]

variable [Fintype Z] in
/-- The payoff contribution of a garbled report is a weighted sum of the original contributions,
using the probability of mapping each original report to that garbled report. -/
theorem signalPayoff_garble (π : FinDist Θ) (P : Θ → FinDist Y) (u : A → Θ → ℝ)
    (M : Y → FinDist Z) (z : Z) (a : A) :
    signalPayoff π (fun θ ↦ FinDist.finMixture (P θ) M) u z a =
      ∑ y, (M y).pmf z * signalPayoff π P u y a := by
  simp only [signalPayoff, FinDist.finMixture_pmf]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ac_rfl

variable [Fintype A] [Nonempty A]

/-- Value of an experiment when an action can be chosen independently at every report. -/
noncomputable def decisionValue (π : FinDist Θ) (P : Θ → FinDist Y) (u : A → Θ → ℝ) : ℝ :=
  ∑ y, Finset.univ.sup' Finset.univ_nonempty (signalPayoff π P u y)

/-- The experiment value upper bounds the expected payoff of every report-contingent rule. -/
theorem rulePayoff_le_decisionValue (π : FinDist Θ) (P : Θ → FinDist Y) (u : A → Θ → ℝ)
    (rule : Y → A) : rulePayoff π P u rule ≤ decisionValue π P u := by
  rw [rulePayoff_eq_sum, decisionValue]
  exact Finset.sum_le_sum fun y _ ↦
    Finset.le_sup' (signalPayoff π P u y) (Finset.mem_univ (rule y))

/-- A deterministic report-contingent rule attains the experiment value. -/
theorem exists_rulePayoff_eq_decisionValue (π : FinDist Θ) (P : Θ → FinDist Y) (u : A → Θ → ℝ) :
    ∃ rule : Y → A, rulePayoff π P u rule = decisionValue π P u := by
  classical
  have h (y : Y) := Finset.exists_mem_eq_sup' Finset.univ_nonempty (signalPayoff π P u y)
  choose rule _ hrule using h
  rw [decisionValue]
  exact ⟨rule, (rulePayoff_eq_sum π P u rule).trans
    (Finset.sum_congr rfl fun y _ ↦ (hrule y).symm)⟩

variable [Fintype Z]

/-- Replacing the report with a stochastic garbling weakly decreases decision value. -/
theorem decisionValue_garble_le (π : FinDist Θ) (P : Θ → FinDist Y) (u : A → Θ → ℝ)
    (M : Y → FinDist Z) :
    decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) u ≤ decisionValue π P u := by
  obtain ⟨rule, hrule⟩ := exists_rulePayoff_eq_decisionValue π
    (fun θ ↦ FinDist.finMixture (P θ) M) u
  rw [← hrule, rulePayoff_eq_sum]
  simp_rw [signalPayoff_garble]
  calc
    _ = ∑ y, ∑ z, (M y).pmf z * signalPayoff π P u y (rule z) := Finset.sum_comm
    _ ≤ ∑ y, ∑ z, (M y).pmf z * Finset.univ.sup' Finset.univ_nonempty
          (signalPayoff π P u y) := by
      exact Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun z _ ↦
        mul_le_mul_of_nonneg_left
          (Finset.le_sup' (signalPayoff π P u y) (Finset.mem_univ (rule z))) ((M y).nonneg z)
    _ = decisionValue π P u := by
      simp_rw [decisionValue, ← Finset.sum_mul, FinDist.sum_one, one_mul]

/-- Any experiment is at least as valuable as observing a single constant report. -/
theorem decisionValue_noInfo_le (π : FinDist Θ) (P : Θ → FinDist Y) (u : A → Θ → ℝ) :
    decisionValue π (fun _ ↦ FinDist.pure ()) u ≤ decisionValue π P u := by
  have h (θ : Θ) : FinDist.finMixture (P θ) (fun _ ↦ FinDist.pure ()) = FinDist.pure () := by
    apply FinDist.ext
    intro z
    cases z
    simp only [FinDist.finMixture_pmf, FinDist.pure_pmf_self, mul_one, FinDist.sum_one]
  simpa only [h] using decisionValue_garble_le π P u (fun _ ↦ FinDist.pure ())

/-- Revealing the state is at least as valuable as any experiment on that state. -/
theorem decisionValue_le_perfect [DecidableEq Θ] (π : FinDist Θ) (P : Θ → FinDist Y)
    (u : A → Θ → ℝ) :
    decisionValue π P u ≤ decisionValue π (fun θ ↦ FinDist.pure θ) u := by
  simpa only [FinDist.finMixture_pure_left] using
    decisionValue_garble_le π (fun θ ↦ FinDist.pure θ) u P

end MathEconLib.Decision
