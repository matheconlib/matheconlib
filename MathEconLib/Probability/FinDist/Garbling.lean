/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLib.Probability.FinDist.Bayes

/-!
# Posterior averaging under garbling

An experiment `π` draws a fine signal `s` in state `ω`. A garbling `K` then draws a coarse
report `z` using only `s`. Its row in state `ω` is `finMixture (π ω) K`.

Given a coarse report, a receiver averages the fine posteriors using the conditional law
of the fine signal given that report. Bayes' rule applied to `K` with prior `signalLaw prior π`
gives precisely these weights. Thus each coarse posterior splits into fine posteriors.
An unsent fine signal receives zero weight, so its assigned belief is immaterial.

For the posterior comparison, see David Blackwell (1951), *Comparison of Experiments*,
[Theorem 6](https://digicoll.lib.berkeley.edu/record/112749/files/math_s2_article-08.pdf).
We prove the forward implication for a given finite garbling at an arbitrary fixed prior.
The posterior identities impose no restrictions on experiment rows at zero-prior states.
-/

@[expose] public noncomputable section

open BigOperators

namespace MathEconLib.Probability.FinDist

variable {Ω S Z : Type*} [Fintype Ω] [Fintype S] [Fintype Z]
    (prior : FinDist Ω) (π : Ω → FinDist S) (K : S → FinDist Z)

/-- The law of the garbled report is obtained by applying `K` to the fine signal law. -/
theorem signalLaw_garble :
    signalLaw prior (fun ω ↦ finMixture (π ω) K) = signalLaw (signalLaw prior π) K :=
  (finMixture_assoc prior π K).symm

/-- The joint probability of state `ω` and report `z` is the sum over fine signals of
their joint probabilities with `z` times their posterior probabilities of `ω`.
This identity also holds for reports of probability zero. -/
theorem jointLaw_garble (μ : S → FinDist Ω)
    (hμ : ∀ s (h : 0 < (signalLaw prior π).pmf s), μ s = posterior prior π s h)
    (ω : Ω) (z : Z) :
    (jointLaw prior (fun x ↦ finMixture (π x) K)).pmf (ω, z) =
      ∑ s, (jointLaw (signalLaw prior π) K).pmf (s, z) * (μ s).pmf ω := by
  change prior.pmf ω * (finMixture (π ω) K).pmf z =
    ∑ s, (signalLaw prior π).pmf s * (K s).pmf z * (μ s).pmf ω
  rw [finMixture_pmf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← mul_assoc, mul_right_comm ((signalLaw prior π).pmf s)]
  rcases ((signalLaw prior π).nonneg s).lt_or_eq with hs | hs
  · rw [hμ s hs, signalLaw_mul_posterior_pmf]
  · rw [← hs, zero_mul, prior_mul_eq_zero_of_signalLaw_eq_zero hs.symm]

/-- The posterior after a positive-probability coarse report is the mixture of the
fine posteriors conditional on that report. The family `μ` may be filled in arbitrarily
at fine signals that have zero probability under `prior`. -/
theorem posterior_garble (μ : S → FinDist Ω)
    (hμ : ∀ s (h : 0 < (signalLaw prior π).pmf s), μ s = posterior prior π s h)
    (z : Z) (hz : 0 < (signalLaw prior (fun ω ↦ finMixture (π ω) K)).pmf z) :
    posterior prior (fun ω ↦ finMixture (π ω) K) z hz =
      finMixture (posterior (signalLaw prior π) K z
        (by rw [← signalLaw_garble prior π K]; exact hz)) μ := by
  apply FinDist.ext
  intro ω
  apply mul_left_cancel₀ hz.ne'
  rw [signalLaw_mul_posterior_pmf]
  refine (jointLaw_garble prior π K μ hμ ω z).trans ?_
  rw [finMixture_pmf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hK : 0 < (signalLaw (signalLaw prior π) K).pmf z := by
    rw [← signalLaw_garble prior π K]
    exact hz
  have hmass := signalLaw_mul_posterior_pmf (signalLaw prior π) K z hK s
  rw [← signalLaw_garble prior π K] at hmass
  rw [jointLaw_pmf, ← mul_assoc]
  exact congrArg (fun x ↦ x * (μ s).pmf ω) hmass.symm

/-- Fine signals split each coarse posterior, with weights given by the posterior
distribution of fine signals after observing the coarse report. -/
theorem isSplitting_posterior_garble (μ : S → FinDist Ω)
    (hμ : ∀ s (h : 0 < (signalLaw prior π).pmf s), μ s = posterior prior π s h)
    (z : Z) (hz : 0 < (signalLaw prior (fun ω ↦ finMixture (π ω) K)).pmf z) :
    IsSplitting (posterior prior (fun ω ↦ finMixture (π ω) K) z hz)
      (posterior (signalLaw prior π) K z (by rw [← signalLaw_garble prior π K]; exact hz)) μ :=
  (posterior_garble prior π K μ hμ z hz).symm

/-- A conditional expectation given the coarse report can be computed by averaging
the conditional expectations given the fine signals. -/
theorem expect_posterior_garble {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (μ : S → FinDist Ω)
    (hμ : ∀ s (h : 0 < (signalLaw prior π).pmf s), μ s = posterior prior π s h)
    (z : Z) (hz : 0 < (signalLaw prior (fun ω ↦ finMixture (π ω) K)).pmf z) (f : Ω → V) :
    (posterior prior (fun ω ↦ finMixture (π ω) K) z hz).expect f =
      (posterior (signalLaw prior π) K z
        (by rw [← signalLaw_garble prior π K]; exact hz)).expect fun s ↦ (μ s).expect f := by
  rw [posterior_garble prior π K μ hμ z hz, expect_finMixture]

end MathEconLib.Probability.FinDist
