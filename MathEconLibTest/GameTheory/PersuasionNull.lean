/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLibExamples.GameTheory.ProsecutorJudge

/-!
# Null signals and zero-prior states

Take the prior that puts all mass on a guilty defendant, so innocence has zero prior probability.
The Kamenica–Gentzkow signal and full disclosure differ only at that state, so they have the same
signal law and the same posteriors. The Kamenica–Gentzkow signal then never recommends acquittal,
and Bayes plausibility holds whatever belief is attached to that unsent signal. A splitting that
puts positive weight on a belief charging innocence is rejected.
-/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.Probability.FinDist
open MathEconLibExamples.GameTheory.ProsecutorJudge

namespace MathEconLibTest.GameTheory.Persuasion.Null

/-- Only the guilty state has positive prior probability. -/
lemma rows_agree (ω : Bool) (hω : (FinDist.pure true).pmf ω ≠ 0) :
    kgSignal ω = fullDisclosure ω := by
  cases ω
  · exact absurd (FinDist.pure_pmf_of_ne (by decide)) hω
  · rfl

example : signalLaw (FinDist.pure true) kgSignal = signalLaw (FinDist.pure true) fullDisclosure :=
  signalLaw_congr rows_agree

example (s : Bool) (h : 0 < (signalLaw (FinDist.pure true) kgSignal).pmf s)
    (h' : 0 < (signalLaw (FinDist.pure true) fullDisclosure).pmf s) :
    posterior (FinDist.pure true) kgSignal s h =
      posterior (FinDist.pure true) fullDisclosure s h' :=
  posterior_congr_of_prior rows_agree s h h'

lemma signalLaw_false : (signalLaw (FinDist.pure true) kgSignal).pmf false = 0 := by
  rw [signalLaw_pmf]
  simp [kgSignal]

lemma posterior_true (h : 0 < (signalLaw (FinDist.pure true) kgSignal).pmf true) :
    posterior (FinDist.pure true) kgSignal true h = FinDist.pure true := by
  have hlaw : (signalLaw (FinDist.pure true) kgSignal).pmf true = 1 := by
    rw [signalLaw_pmf]
    simp [kgSignal]
  ext ω
  change (posterior _ kgSignal true h).pmf ω = (FinDist.pure true).pmf ω
  rw [posterior_pmf, hlaw, div_one]
  cases ω <;> simp [kgSignal]

/-- Any belief may be attached to the unsent acquittal recommendation. -/
example (ν : FinDist Bool) :
    IsSplitting (FinDist.pure true) (signalLaw (FinDist.pure true) kgSignal)
      (fun s ↦ if s then FinDist.pure true else ν) := by
  refine isSplitting_posterior _ _ _ fun s h ↦ ?_
  cases s
  · rw [signalLaw_false] at h
    exact absurd h (lt_irrefl 0)
  · exact (posterior_true h).symm

/-- Without full support, the signal law and posteriors do not determine the experiment: the two
signals share both, but differ at the innocent state. -/
example : signalLaw (FinDist.pure true) kgSignal = signalLaw (FinDist.pure true) fullDisclosure ∧
    (∀ s h h', posterior (FinDist.pure true) kgSignal s h =
      posterior (FinDist.pure true) fullDisclosure s h') ∧ kgSignal ≠ fullDisclosure := by
  refine ⟨signalLaw_congr rows_agree, posterior_congr_of_prior rows_agree, fun h ↦ ?_⟩
  have h' : (3 / 7 : ℝ) = (FinDist.pure false).pmf true := congrArg (fun π ↦ (π false).pmf true) h
  rw [FinDist.pure_pmf_of_ne (by decide)] at h'
  norm_num at h'

/-- A positive weight on a belief that charges a zero-prior state is not a splitting. -/
example : ¬ IsSplitting (FinDist.pure true) (FinDist.pure true) fun _ ↦ FinDist.uniform := by
  intro hsplit
  have h := belief_pmf_eq_zero_of_prior_eq_zero hsplit
    (FinDist.pure_pmf_of_ne (show true ≠ false by decide)) (s := true)
    (by rw [FinDist.pure_pmf_self]; norm_num)
  rw [FinDist.uniform_pmf] at h
  norm_num at h

end MathEconLibTest.GameTheory.Persuasion.Null
