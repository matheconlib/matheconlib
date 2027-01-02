/-
Copyright (c) 2026 Daniel Lyng, Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng, Arthur Freitas Ramos
-/
module

public import MathEconLib.Probability.FinDist.ConditionalOn
public import MathEconLib.Probability.FinDist.Expect
import MathEconLib.Probability.FinDist.ConditionalExpect

/-!
# Signals, posteriors and Bayes-plausible splittings

A signal kernel `π : Ω → FinDist S` is a finite Blackwell experiment: one law of the signal for each
state, chosen without reference to a prior. A prior `prior : FinDist Ω` and an experiment induce a
joint law of the state and the signal, a marginal law of the signal, and a posterior on
every signal of positive probability. Posteriors take that positivity as an explicit witness, as
`FinDist.conditionalOn` does; no posterior is assigned to a signal that is never sent.

A **splitting** of a prior is a finite mixture of beliefs that averages back to it. Every signal
splits the prior into its posteriors (Bayes plausibility), and every splitting indexed by `S` is
induced by some signal with signal set `S`, for an arbitrary prior. The construction needs no
full-support assumption: at a zero-prior state, Bayes plausibility forces every weighted belief to
vanish, so the likelihood row there is irrelevant.

Conversely, the signal law and the posteriors of an experiment determine its rows on the support of
the prior, and all of its rows when the prior has full support. Rows at zero-prior states cannot be
recovered.

## Main definitions

* `FinDist.jointLaw`: The joint law of the state and the signal.
* `FinDist.signalLaw`: The marginal law of the signal.
* `FinDist.posterior`: Bayes's rule on a signal of positive probability.
* `FinDist.IsSplitting`: A mixture of beliefs averages back to the prior.
* `FinDist.splittingSignal`: The signal that induces a given splitting.

## Main statements

* `FinDist.expect_posterior`: Posterior expectations are conditional expectations of the joint
  law given the signal.
* `FinDist.signalLaw_congr`, `FinDist.posterior_congr_of_prior`: Likelihood rows at zero-prior
  states affect neither the signal law nor the posteriors.
* `FinDist.isSplitting_posterior`: Signal-induced posteriors are Bayes plausible.
* `FinDist.signalLaw_splittingSignal`, `FinDist.posterior_splittingSignal`: The constructed
  signal has the splitting weights as its signal law and the splitting beliefs as its posteriors.
* `FinDist.isSplitting_iff_exists_signal`: A splitting indexed by `S` is exactly the signal law
  and positive-signal posteriors of some signal with signal set `S`.
* `FinDist.splittingSignal_posterior`, `FinDist.splittingSignal_posterior_eq`: Rebuilding an
  experiment from its signal law and posteriors returns its rows on the support of the prior, and
  the experiment itself under full support.

## References

Robert J. Aumann and Michael B. Maschler (1995), *Repeated Games with Incomplete Information*, MIT
Press. Chapter 1 reprints their 1966 report *Game-Theoretic Aspects of Gradual Disarmament*, an
antecedent of the splitting construction.
[Publisher](https://mitpress.mit.edu/9780262526265/repeated-games-with-incomplete-information/).

David Blackwell (1951), *Comparison of Experiments*, Proceedings of the Second Berkeley Symposium
on Mathematical Statistics and Probability, 93–102, p. 95 (standard experiments, the
uniform-prior case).
[Source](https://digicoll.lib.berkeley.edu/record/112749/files/math_s2_article-08.pdf).

Emir Kamenica and Matthew Gentzkow (2011), *Bayesian persuasion*, American Economic Review
**101**(6), 2590–2615, Proposition 1 and its proof. [DOI](https://doi.org/10.1257/aer.101.6.2590).

The statements and the splitting construction are adapted from Daniel Lyng's Econlib,
`MechanismDesign/InformationDesign/Persuasion/Finite/{Basic,Splitting}.lean` at commit
[`d7bd947`](https://github.com/danlyng/Econlib/tree/d7bd9477476cade1c6695c8891746048ceddc52f),
Apache 2.0. The adaptation works over arbitrary finite types and replaces the prior-valued
posterior on null signals by an explicit positive-mass witness.

## Tags

bayes rule, posterior, bayes plausibility, splitting, persuasion
-/

@[expose] public noncomputable section

open BigOperators

namespace MathEconLib.Probability

namespace FinDist

variable {Ω S : Type*} [Fintype Ω] [Fintype S]

/-! ## Joint and signal laws -/

/-- The joint law of the state and the signal: draw the state from `prior`, then the signal from
its row of `π`. -/
def jointLaw (prior : FinDist Ω) (π : Ω → FinDist S) : FinDist (Ω × S) :=
  ⟨fun x ↦ prior.pmf x.1 * (π x.1).pmf x.2,
    fun x ↦ mul_nonneg (prior.nonneg _) ((π _).nonneg _), by
      simp only [Fintype.sum_prod_type, ← Finset.mul_sum, FinDist.sum_one, mul_one]⟩

/-- Mass of a state and a signal under the joint law. -/
@[simp] lemma jointLaw_apply (prior : FinDist Ω) (π : Ω → FinDist S) (x : Ω × S) :
    jointLaw prior π x = prior x.1 * π x.1 x.2 := rfl

/-- The probability mass function of the joint law. -/
lemma jointLaw_pmf (prior : FinDist Ω) (π : Ω → FinDist S) (x : Ω × S) :
    (jointLaw prior π).pmf x = prior.pmf x.1 * (π x.1).pmf x.2 := rfl

/-- The marginal law of the signal, the prior mixture of the likelihood rows. -/
def signalLaw (prior : FinDist Ω) (π : Ω → FinDist S) : FinDist S :=
  finMixture prior π

/-- The probability of a signal is its prior-weighted likelihood. -/
lemma signalLaw_pmf (prior : FinDist Ω) (π : Ω → FinDist S) (s : S) :
    (signalLaw prior π).pmf s = ∑ ω, prior.pmf ω * (π ω).pmf s := rfl

/-- The probability of a signal is the joint mass of the event that it is sent. -/
lemma probEvent_jointLaw_snd [DecidableEq S] (prior : FinDist Ω) (π : Ω → FinDist S) (s : S) :
    (jointLaw prior π).probEvent {x | x.2 = s} = (signalLaw prior π).pmf s := by
  rw [probEvent_eq_sum_ite, Fintype.sum_prod_type, signalLaw_pmf]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp only [Set.mem_ofPred_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

/-- A signal that is never sent has zero joint mass with every state. -/
lemma prior_mul_eq_zero_of_signalLaw_eq_zero {prior : FinDist Ω} {π : Ω → FinDist S} {s : S}
    (h : (signalLaw prior π).pmf s = 0) (ω : Ω) : prior.pmf ω * (π ω).pmf s = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun ω _ ↦ mul_nonneg (prior.nonneg ω) ((π ω).nonneg s)).mp
    h ω (Finset.mem_univ ω)

/-- Likelihood rows at zero-prior states do not affect the signal law. -/
lemma signalLaw_congr {prior : FinDist Ω} {π π' : Ω → FinDist S}
    (h : ∀ ω, prior.pmf ω ≠ 0 → π ω = π' ω) : signalLaw prior π = signalLaw prior π' :=
  finMixture_congr h

/-! ## Posteriors -/

/-- **Bayes's rule.** The posterior over states after a signal of positive probability. -/
def posterior (prior : FinDist Ω) (π : Ω → FinDist S) (s : S)
    (h : 0 < (signalLaw prior π).pmf s) : FinDist Ω :=
  ⟨fun ω ↦ prior.pmf ω * (π ω).pmf s / (signalLaw prior π).pmf s,
    fun ω ↦ div_nonneg (mul_nonneg (prior.nonneg ω) ((π ω).nonneg s)) h.le, by
      rw [← Finset.sum_div, ← signalLaw_pmf, div_self h.ne']⟩

/-- Posterior mass is joint mass divided by signal mass. -/
lemma posterior_pmf (prior : FinDist Ω) (π : Ω → FinDist S) (s : S)
    (h : 0 < (signalLaw prior π).pmf s) (ω : Ω) :
    (posterior prior π s h).pmf ω = prior.pmf ω * (π ω).pmf s / (signalLaw prior π).pmf s :=
  rfl

/-- Signal mass times posterior mass recovers the joint mass. -/
lemma signalLaw_mul_posterior_pmf (prior : FinDist Ω) (π : Ω → FinDist S) (s : S)
    (h : 0 < (signalLaw prior π).pmf s) (ω : Ω) :
    (signalLaw prior π).pmf s * (posterior prior π s h).pmf ω = prior.pmf ω * (π ω).pmf s := by
  rw [posterior_pmf, mul_div_cancel₀ _ h.ne']

/-- The posterior does not depend on the positivity witness. -/
lemma posterior_congr {prior : FinDist Ω} {π : Ω → FinDist S} {s : S}
    (h h' : 0 < (signalLaw prior π).pmf s) : posterior prior π s h = posterior prior π s h' :=
  rfl

/-- Likelihood rows at zero-prior states do not affect any posterior. -/
lemma posterior_congr_of_prior {prior : FinDist Ω} {π π' : Ω → FinDist S}
    (hπ : ∀ ω, prior.pmf ω ≠ 0 → π ω = π' ω) (s : S) (h : 0 < (signalLaw prior π).pmf s)
    (h' : 0 < (signalLaw prior π').pmf s) : posterior prior π s h = posterior prior π' s h' := by
  ext ω
  change prior.pmf ω * (π ω).pmf s / (signalLaw prior π).pmf s =
    prior.pmf ω * (π' ω).pmf s / (signalLaw prior π').pmf s
  rw [signalLaw_congr hπ]
  by_cases hω : prior.pmf ω = 0
  · rw [hω, zero_mul, zero_mul]
  · rw [hπ ω hω]

/-- A state of zero prior probability has zero posterior probability. -/
lemma posterior_pmf_eq_zero_of_prior_eq_zero (prior : FinDist Ω) (π : Ω → FinDist S) (s : S)
    (h : 0 < (signalLaw prior π).pmf s) {ω : Ω} (hω : prior.pmf ω = 0) :
    (posterior prior π s h).pmf ω = 0 := by
  rw [posterior_pmf, hω, zero_mul, zero_div]

/-- Signal mass times a posterior expectation is the joint-weighted sum over states. -/
lemma signalLaw_mul_expect_posterior (prior : FinDist Ω) (π : Ω → FinDist S) (s : S)
    (h : 0 < (signalLaw prior π).pmf s) (f : Ω → ℝ) :
    (signalLaw prior π).pmf s * (posterior prior π s h).expect f =
      ∑ ω, prior.pmf ω * (π ω).pmf s * f ω := by
  rw [expect_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [smul_eq_mul, ← mul_assoc, signalLaw_mul_posterior_pmf]

/-- **Posterior expectations are conditional expectations.** Integrating a function of the state
against the posterior is the same as integrating it against the joint law conditioned on the
signal. This connects posteriors with the positive-mass conditioning API. -/
theorem expect_posterior [DecidableEq S] {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (prior : FinDist Ω) (π : Ω → FinDist S) (s : S) (h : 0 < (signalLaw prior π).pmf s)
    (h' : 0 < (jointLaw prior π).probEvent {x | x.2 = s}) (f : Ω → V) :
    (posterior prior π s h).expect f =
      ((jointLaw prior π).conditionalOn {x | x.2 = s} h').expect fun x ↦ f x.1 := by
  rw [expect_conditionalOn, probEvent_jointLaw_snd, Finset.sum_filter, Fintype.sum_prod_type,
    expect_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp only [Set.mem_ofPred_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [posterior_pmf, smul_smul, div_eq_inv_mul]
  rfl

/-! ## Splittings -/

/-- A **splitting** of `prior` into beliefs `μ` with weights `w`: the mixture of the beliefs is the
prior. -/
def IsSplitting (prior : FinDist Ω) (w : FinDist S) (μ : S → FinDist Ω) : Prop :=
  finMixture w μ = prior

/-- A splitting is a pointwise average of the beliefs. -/
lemma isSplitting_iff (prior : FinDist Ω) (w : FinDist S) (μ : S → FinDist Ω) :
    IsSplitting prior w μ ↔ ∀ ω, ∑ s, w.pmf s * (μ s).pmf ω = prior.pmf ω := by
  rw [IsSplitting, FinDist.ext_iff]
  rfl

/-- **Bayes plausibility.** The posteriors of a signal split the prior with the signal law as
weights. The beliefs assigned to signals that are never sent are arbitrary. -/
theorem isSplitting_posterior (prior : FinDist Ω) (π : Ω → FinDist S) (μ : S → FinDist Ω)
    (hμ : ∀ s (h : 0 < (signalLaw prior π).pmf s), μ s = posterior prior π s h) :
    IsSplitting prior (signalLaw prior π) μ := by
  rw [isSplitting_iff]
  intro ω
  have hterm : ∀ s, (signalLaw prior π).pmf s * (μ s).pmf ω = prior.pmf ω * (π ω).pmf s := by
    intro s
    rcases ((signalLaw prior π).nonneg s).lt_or_eq with hs | hs
    · rw [hμ s hs, signalLaw_mul_posterior_pmf]
    · rw [← hs, zero_mul, prior_mul_eq_zero_of_signalLaw_eq_zero hs.symm]
  simp_rw [hterm, ← Finset.mul_sum, FinDist.sum_one, mul_one]

/-- Under a splitting, a state of zero prior probability carries no weighted belief. -/
lemma weight_mul_belief_eq_zero_of_prior_eq_zero {prior : FinDist Ω} {w : FinDist S}
    {μ : S → FinDist Ω} (hsplit : IsSplitting prior w μ) {ω : Ω} (hω : prior.pmf ω = 0)
    (s : S) : w.pmf s * (μ s).pmf ω = 0 := by
  have hsum : ∑ s, w.pmf s * (μ s).pmf ω = 0 := ((isSplitting_iff _ _ _).mp hsplit ω).trans hω
  exact (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ mul_nonneg (w.nonneg s) ((μ s).nonneg ω)).mp
    hsum s (Finset.mem_univ s)

/-- Under a splitting, a belief with positive weight puts no mass on a zero-prior state. -/
lemma belief_pmf_eq_zero_of_prior_eq_zero {prior : FinDist Ω} {w : FinDist S}
    {μ : S → FinDist Ω} (hsplit : IsSplitting prior w μ) {ω : Ω} (hω : prior.pmf ω = 0)
    {s : S} (hs : 0 < w.pmf s) : (μ s).pmf ω = 0 :=
  (mul_eq_zero.mp (weight_mul_belief_eq_zero_of_prior_eq_zero hsplit hω s)).resolve_left hs.ne'

/-- **The signal inducing a splitting.** At a state of positive prior probability, the likelihood
of `s` is `w s * μ s ω / prior ω` (Bayes's rule inverted). At a zero-prior state the row is
irrelevant and is set to `w`. -/
def splittingSignal (prior : FinDist Ω) (w : FinDist S) (μ : S → FinDist Ω)
    (hsplit : IsSplitting prior w μ) (ω : Ω) : FinDist S :=
  if hω : prior.pmf ω = 0 then w
  else
    ⟨fun s ↦ w.pmf s * (μ s).pmf ω / prior.pmf ω,
      fun s ↦ div_nonneg (mul_nonneg (w.nonneg s) ((μ s).nonneg ω)) (prior.nonneg ω), by
        rw [← Finset.sum_div, (isSplitting_iff _ _ _).mp hsplit ω, div_self hω]⟩

/-- The joint mass of a state and a signal under the constructed signal is the weighted belief. -/
lemma prior_mul_splittingSignal_pmf (prior : FinDist Ω) (w : FinDist S) (μ : S → FinDist Ω)
    (hsplit : IsSplitting prior w μ) (ω : Ω) (s : S) :
    prior.pmf ω * (splittingSignal prior w μ hsplit ω).pmf s = w.pmf s * (μ s).pmf ω := by
  unfold splittingSignal
  split_ifs with hω
  · rw [hω, zero_mul, weight_mul_belief_eq_zero_of_prior_eq_zero hsplit hω]
  · exact mul_div_cancel₀ _ hω

/-- The constructed signal has the splitting weights as its signal law. -/
theorem signalLaw_splittingSignal (prior : FinDist Ω) (w : FinDist S) (μ : S → FinDist Ω)
    (hsplit : IsSplitting prior w μ) : signalLaw prior (splittingSignal prior w μ hsplit) = w := by
  ext s
  change (signalLaw prior _).pmf s = w.pmf s
  rw [signalLaw_pmf]
  simp_rw [prior_mul_splittingSignal_pmf, ← Finset.mul_sum, FinDist.sum_one, mul_one]

/-- The constructed signal has the splitting beliefs as its posteriors on every signal it sends. -/
theorem posterior_splittingSignal (prior : FinDist Ω) (w : FinDist S) (μ : S → FinDist Ω)
    (hsplit : IsSplitting prior w μ) (s : S)
    (h : 0 < (signalLaw prior (splittingSignal prior w μ hsplit)).pmf s) :
    posterior prior (splittingSignal prior w μ hsplit) s h = μ s := by
  have hw : (signalLaw prior (splittingSignal prior w μ hsplit)).pmf s = w.pmf s := by
    rw [signalLaw_splittingSignal]
  ext ω
  change (posterior prior _ s h).pmf ω = (μ s).pmf ω
  rw [posterior_pmf, prior_mul_splittingSignal_pmf, hw,
    mul_div_cancel_left₀ _ (hw ▸ h).ne']

/-- **Splittings are exactly signal-induced posteriors** (Kamenica and Gentzkow 2011). Weights
`w` and beliefs `μ` indexed by `S` split the prior if and only if some signal with signal set
`S` has signal law `w` and posterior `μ s` on every signal it sends. -/
theorem isSplitting_iff_exists_signal (prior : FinDist Ω) (w : FinDist S)
    (μ : S → FinDist Ω) :
    IsSplitting prior w μ ↔ ∃ π : Ω → FinDist S, signalLaw prior π = w ∧
      ∀ s (h : 0 < (signalLaw prior π).pmf s), posterior prior π s h = μ s := by
  constructor
  · intro hsplit
    exact ⟨splittingSignal prior w μ hsplit, signalLaw_splittingSignal prior w μ hsplit,
      posterior_splittingSignal prior w μ hsplit⟩
  · rintro ⟨π, rfl, hπ⟩
    exact isSplitting_posterior prior π μ fun s h ↦ (hπ s h).symm

/-- **Round trip on the support.** Rebuild an experiment from its signal law and any beliefs that
agree with its posteriors on the signals that are sent. At every state of positive prior
probability the result has the original row. At a zero-prior state it need not. -/
theorem splittingSignal_posterior (prior : FinDist Ω) (π : Ω → FinDist S) (μ : S → FinDist Ω)
    (hμ : ∀ s (h : 0 < (signalLaw prior π).pmf s), μ s = posterior prior π s h) {ω : Ω}
    (hω : prior.pmf ω ≠ 0) :
    splittingSignal prior (signalLaw prior π) μ (isSplitting_posterior prior π μ hμ) ω = π ω := by
  ext s
  refine mul_left_cancel₀ hω ?_
  refine (prior_mul_splittingSignal_pmf prior _ μ _ ω s).trans ?_
  rcases ((signalLaw prior π).nonneg s).lt_or_eq with hs | hs
  · rw [hμ s hs, signalLaw_mul_posterior_pmf]
    rfl
  · rw [← hs, zero_mul]
    exact (prior_mul_eq_zero_of_signalLaw_eq_zero hs.symm ω).symm

/-- **Round trip under full support.** If every state has positive prior probability, an experiment
is recovered exactly from its signal law and its posteriors on the signals that are sent. -/
theorem splittingSignal_posterior_eq (prior : FinDist Ω) (π : Ω → FinDist S) (μ : S → FinDist Ω)
    (hμ : ∀ s (h : 0 < (signalLaw prior π).pmf s), μ s = posterior prior π s h)
    (hprior : ∀ ω, prior.pmf ω ≠ 0) :
    splittingSignal prior (signalLaw prior π) μ (isSplitting_posterior prior π μ hμ) = π :=
  funext fun ω ↦ splittingSignal_posterior prior π μ hμ (hprior ω)

end FinDist

end MathEconLib.Probability
