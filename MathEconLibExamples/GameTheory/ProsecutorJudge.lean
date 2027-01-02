/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.GameTheory.Strategic.Bayesian.Persuasion
import Mathlib.Tactic.NormNum

/-!
# The prosecutor and the judge

The opening example of Kamenica and Gentzkow (2011). The state is `true` when the defendant is
guilty, with prior probability `3/10`. The judge convicts exactly when the posterior probability of
guilt is at least `1/2`, and the prosecutor wants a conviction.

Without information the judge acquits. Full disclosure convicts with probability `3/10`. The
Kamenica–Gentzkow signal always reports `true` (recommending conviction) on a guilty defendant, and
on an innocent one with probability `3/7`. Its posteriors are `1/2` and `0`, so the judge
convicts with probability `3/5`. No signal, over any finite signal set, does better: Bayes
plausibility gives mean posterior guilt of `3/10`, and the conviction indicator is at most twice
posterior guilt, so conviction probability is at most `3/5`. Reading the signal as a
recommendation, following it is obedient for a judge who is rewarded for a correct verdict.

## Main statements

* `senderValue_kgSignal`: The Kamenica–Gentzkow signal convicts with probability `3/5`.
* `senderValue_le`: Every signal convicts with probability at most `3/5`.
* `senderValue_fullDisclosure`: Full disclosure convicts with probability `3/10`.
* `isObedient_kgSignal`: Following the recommendation is obedient.
-/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.Probability.FinDist MathEconLib.GameTheory
open MathEconLib.GameTheory.Persuasion

namespace MathEconLibExamples.GameTheory.ProsecutorJudge

/-- The prior: the defendant is guilty (`true`) with probability `3/10`. -/
def prior : FinDist Bool :=
  ⟨fun ω ↦ if ω then 3 / 10 else 7 / 10, fun ω ↦ by cases ω <;> norm_num, by
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]; norm_num⟩

/-- The judge convicts exactly when the posterior probability of guilt is at least `1/2`. The
prosecutor's payoff is the probability of conviction. -/
def convicts (μ : FinDist Bool) : ℝ :=
  if 1 / 2 ≤ μ.pmf true then 1 else 0

/-- The Kamenica–Gentzkow signal. Signal `true` recommends conviction. -/
def kgSignal (ω : Bool) : FinDist Bool :=
  if ω then FinDist.pure true
  else ⟨fun s ↦ if s then 3 / 7 else 4 / 7, fun s ↦ by cases s <;> norm_num, by
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]; norm_num⟩

/-- Full disclosure reveals the state. -/
def fullDisclosure (ω : Bool) : FinDist Bool := FinDist.pure ω

lemma prior_true : prior.pmf true = 3 / 10 := rfl

lemma prior_false : prior.pmf false = 7 / 10 := rfl

lemma signalLaw_kgSignal_true : (signalLaw prior kgSignal).pmf true = 3 / 5 := by
  simp only [signalLaw_pmf, Fintype.sum_bool, kgSignal, ite_true, Bool.false_eq_true, ite_false,
    prior_true, prior_false, FinDist.pure_pmf_self]
  change 3 / 10 * 1 + 7 / 10 * (3 / 7 : ℝ) = 3 / 5
  norm_num

lemma signalLaw_kgSignal_false : (signalLaw prior kgSignal).pmf false = 2 / 5 := by
  simp only [signalLaw_pmf, Fintype.sum_bool, kgSignal, ite_true, Bool.false_eq_true, ite_false,
    prior_true, prior_false]
  change 3 / 10 * (FinDist.pure true).pmf false + 7 / 10 * (4 / 7 : ℝ) = 2 / 5
  rw [FinDist.pure_pmf_of_ne (by decide)]
  norm_num

lemma posterior_kgSignal_true (h : 0 < (signalLaw prior kgSignal).pmf true) (ω : Bool) :
    (posterior prior kgSignal true h).pmf ω = 1 / 2 := by
  rw [posterior_pmf, signalLaw_kgSignal_true]
  cases ω
  · change 7 / 10 * (3 / 7 : ℝ) / (3 / 5) = 1 / 2
    norm_num
  · simp only [kgSignal, ite_true, prior_true, FinDist.pure_pmf_self]
    norm_num

lemma posterior_kgSignal_false (h : 0 < (signalLaw prior kgSignal).pmf false) (ω : Bool) :
    (posterior prior kgSignal false h).pmf ω = if ω then 0 else 1 := by
  rw [posterior_pmf, signalLaw_kgSignal_false]
  cases ω
  · change 7 / 10 * (4 / 7 : ℝ) / (2 / 5) = if false = true then 0 else 1
    norm_num
  · simp only [kgSignal, ite_true, prior_true, FinDist.pure_pmf_of_ne (show true ≠ false by decide)]
    norm_num

/-- **The Kamenica–Gentzkow signal convicts with probability `3/5`.** -/
theorem senderValue_kgSignal : senderValue prior kgSignal convicts = 3 / 5 := by
  have ht : 0 < (signalLaw prior kgSignal).pmf true := by rw [signalLaw_kgSignal_true]; norm_num
  have hf : 0 < (signalLaw prior kgSignal).pmf false := by
    rw [signalLaw_kgSignal_false]; norm_num
  rw [senderValue, Fintype.sum_bool, dite_eq_left ht, dite_eq_left hf, convicts, convicts,
    posterior_kgSignal_true, posterior_kgSignal_false, signalLaw_kgSignal_true,
    signalLaw_kgSignal_false]
  norm_num

/-- **No signal convicts more often.** Over any finite signal set, Bayes plausibility gives mean
posterior guilt of `3/10`. The conviction indicator is at most twice posterior guilt, so
conviction probability is at most `3/5`. -/
theorem senderValue_le {S : Type*} [Fintype S] (π : Bool → FinDist S) :
    senderValue prior π convicts ≤ 3 / 5 := by
  have hbound := senderValue_le_of_le_expect prior π convicts (fun ω ↦ if ω then 2 else 0)
    fun μ ↦ by
      rw [expect_eq_sum, Fintype.sum_bool, convicts]
      simp only [ite_true, Bool.false_eq_true, ite_false, smul_eq_mul, mul_zero, add_zero]
      split_ifs with h
      · linarith
      · exact mul_nonneg (μ.nonneg true) (by norm_num)
  have hprior : prior.expect (fun ω : Bool ↦ if ω then (2 : ℝ) else 0) = 3 / 5 := by
    rw [expect_eq_sum, Fintype.sum_bool, prior_true]
    norm_num
  linarith

/-- **Full disclosure convicts only the guilty**, with probability `3/10`. -/
theorem senderValue_fullDisclosure : senderValue prior fullDisclosure convicts = 3 / 10 := by
  have hlaw : ∀ s, (signalLaw prior fullDisclosure).pmf s = prior.pmf s := fun s ↦
    congrArg (fun d : FinDist Bool ↦ d.pmf s) (FinDist.finMixture_pure_right prior)
  have ht : 0 < (signalLaw prior fullDisclosure).pmf true := by
    rw [hlaw, prior_true]; norm_num
  have hf : 0 < (signalLaw prior fullDisclosure).pmf false := by
    rw [hlaw, prior_false]; norm_num
  have hpost : ∀ s (h : 0 < (signalLaw prior fullDisclosure).pmf s),
      (posterior prior fullDisclosure s h).pmf true = if s then 1 else 0 := by
    intro s h
    rw [posterior_pmf, hlaw]
    cases s
    · simp [fullDisclosure]
    · simp only [fullDisclosure, FinDist.pure_pmf_self, mul_one, ite_true]
      exact div_self (by rw [prior_true]; norm_num)
  rw [senderValue, Fintype.sum_bool, dite_eq_left ht, dite_eq_left hf, convicts, convicts, hpost,
    hpost, hlaw, hlaw, prior_true]
  norm_num

/-- The judge is rewarded for a correct verdict: convicting the guilty or acquitting the
innocent. -/
def judgeUtility (ω verdict : Bool) : ℝ :=
  if verdict = ω then 1 else 0

/-- **Following the recommendation is obedient.** After a recommendation to convict the judge is
indifferent, and after a recommendation to acquit, acquittal is strictly better. -/
theorem isObedient_kgSignal :
    BayesCorrelated.IsObedient (receiverGame judgeUtility) prior noSignal
      (recommendationRule kgSignal) := by
  rw [isObedient_iff_posterior]
  intro r h b
  simp only [expect_eq_sum, Fintype.sum_bool, smul_eq_mul, judgeUtility]
  cases r
  · simp only [posterior_kgSignal_false]
    cases b <;> norm_num
  · simp only [posterior_kgSignal_true]
    cases b <;> norm_num

-- The conviction recommendation is weakly optimal, but a judge who acquits on ties
-- never convicts under this same experiment.
example :
    BayesCorrelated.IsObedient (receiverGame judgeUtility) prior noSignal
      (recommendationRule kgSignal) ∧
    senderValue prior kgSignal (fun μ ↦ if 1 / 2 < μ.pmf true then 1 else 0) = 0 := by
  refine ⟨isObedient_kgSignal, ?_⟩
  have ht : 0 < (signalLaw prior kgSignal).pmf true := by rw [signalLaw_kgSignal_true]; norm_num
  have hf : 0 < (signalLaw prior kgSignal).pmf false := by
    rw [signalLaw_kgSignal_false]; norm_num
  rw [senderValue, Fintype.sum_bool, dite_eq_left ht, dite_eq_left hf]
  rw [posterior_kgSignal_true, posterior_kgSignal_false]
  norm_num

end MathEconLibExamples.GameTheory.ProsecutorJudge
