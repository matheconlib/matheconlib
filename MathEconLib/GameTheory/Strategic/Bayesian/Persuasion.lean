/-
Copyright (c) 2026 Daniel Lyng, Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng, Arthur Freitas Ramos
-/
module

public import MathEconLib.GameTheory.Strategic.Bayesian.Correlated
public import MathEconLib.Probability.FinDist.Bayes

/-!
# Finite Bayesian persuasion

A sender commits to a signal `π : Ω → FinDist S` about a finite state. A receiver who shares the
prior observes the signal and updates by Bayes's rule. The sender's payoff depends on the
receiver's posterior through a value function `v : FinDist Ω → ℝ`, which typically encodes the
receiver's best response with ties broken in the sender's favour. Signals that are never sent
contribute nothing; their posteriors are never formed.

By Bayes plausibility and its converse (`FinDist.isSplitting_iff_exists_signal`), the sender's
attainable payoffs with signal set `S` are exactly the expected values of `v` over splittings of
the prior indexed by `S`. An affine majorant of `v` bounds every attainable payoff by its prior
value.

With a single receiver who chooses an action, a signal that recommends actions is a decision rule
in the sense of `MathEconLib.GameTheory.BayesCorrelated`. Following every recommendation is
obedient exactly when each recommendation sent with positive probability is optimal under its
posterior.

## Main definitions

* `Persuasion.senderValue`: The sender's expected payoff from a signal.
* `Persuasion.receiverGame`: The receiver's decision problem as a one-player game per state.
* `Persuasion.recommendationRule`: A recommendation kernel as a Bayes correlated decision rule
  without original private information.

## Main statements

* `Persuasion.senderValue_eq_expect`: The sender's payoff integrates `v` over the posteriors.
* `Persuasion.exists_senderValue_eq_iff`: Attainable payoffs are splitting values (Kamenica and
  Gentzkow 2011, Proposition 1(i) ⇔ (iii), for a fixed finite set of signal labels).
* `Persuasion.senderValue_le_of_le_expect`: An affine majorant bounds every attainable payoff.
* `Persuasion.isObedient_iff_posterior`: Obedience of a recommendation kernel is posterior
  optimality of every recommendation that is sent.

## References

Emir Kamenica and Matthew Gentzkow (2011), *Bayesian persuasion*, American Economic Review
**101**(6), 2590–2615, Proposition 1. [DOI](https://doi.org/10.1257/aer.101.6.2590).

Dirk Bergemann and Stephen Morris (2016), *Bayes correlated equilibrium and the comparison of
information structures in games*, Theoretical Economics **11**, 487–522.
[DOI](https://doi.org/10.3982/TE1808).

The sender-payoff statements are adapted from Daniel Lyng's Econlib,
`MechanismDesign/InformationDesign/Persuasion/Finite/Basic.lean` at commit
[`d7bd947`](https://github.com/danlyng/Econlib/tree/d7bd9477476cade1c6695c8891746048ceddc52f),
Apache 2.0.

## Tags

persuasion, information design, signal, posterior, obedience
-/

@[expose] public noncomputable section

open BigOperators

namespace MathEconLib.GameTheory.Persuasion

open MathEconLib.Probability MathEconLib.Probability.FinDist

variable {Ω S : Type*} [Fintype Ω] [Fintype S]

/-! ## Sender payoffs -/

/-- The sender's expected payoff from signal `π`: the value of each posterior, weighted by the
probability of its signal. Signals that are never sent contribute zero. -/
def senderValue (prior : FinDist Ω) (π : Ω → FinDist S) (v : FinDist Ω → ℝ) : ℝ :=
  ∑ s, if h : 0 < (signalLaw prior π).pmf s then
    (signalLaw prior π).pmf s * v (posterior prior π s h) else 0

/-- The sender's payoff integrates `v` over any beliefs that agree with the posteriors on the
signals that are sent. -/
theorem senderValue_eq_expect (prior : FinDist Ω) (π : Ω → FinDist S) (v : FinDist Ω → ℝ)
    (μ : S → FinDist Ω)
    (hμ : ∀ s (h : 0 < (signalLaw prior π).pmf s), μ s = posterior prior π s h) :
    senderValue prior π v = (signalLaw prior π).expect fun s ↦ v (μ s) := by
  rw [senderValue, expect_eq_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs with h
  · rw [hμ s h, smul_eq_mul]
  · rw [le_antisymm (not_lt.mp h) ((signalLaw prior π).nonneg s), zero_smul]

/-- Posteriors on the signals that are sent, and the prior on the others. This filler is private:
the public statements never read a belief at a signal that is not sent. -/
private def posteriorOrPrior (prior : FinDist Ω) (π : Ω → FinDist S) (s : S) : FinDist Ω :=
  if h : 0 < (signalLaw prior π).pmf s then posterior prior π s h else prior

private lemma posteriorOrPrior_eq (prior : FinDist Ω) (π : Ω → FinDist S) (s : S)
    (h : 0 < (signalLaw prior π).pmf s) : posteriorOrPrior prior π s = posterior prior π s h :=
  dite_eq_left h

/-- **Attainable sender payoffs are splitting values.** A payoff is attained by some signal with
signal set `S` if and only if it is the expected value of `v` over some splitting of the prior
indexed by `S`. This is Kamenica and Gentzkow (2011), Proposition 1(i) ⇔ (iii), for a fixed finite
set of signal labels. -/
theorem exists_senderValue_eq_iff (prior : FinDist Ω) (v : FinDist Ω → ℝ) (x : ℝ) :
    (∃ π : Ω → FinDist S, senderValue prior π v = x) ↔
      ∃ (w : FinDist S) (μ : S → FinDist Ω),
        IsSplitting prior w μ ∧ (w.expect fun s ↦ v (μ s)) = x := by
  constructor
  · rintro ⟨π, rfl⟩
    refine ⟨signalLaw prior π, posteriorOrPrior prior π,
      isSplitting_posterior prior π _ fun s h ↦ posteriorOrPrior_eq prior π s h, ?_⟩
    exact (senderValue_eq_expect prior π v _ fun s h ↦ posteriorOrPrior_eq prior π s h).symm
  · rintro ⟨w, μ, hsplit, rfl⟩
    refine ⟨splittingSignal prior w μ hsplit, ?_⟩
    rw [senderValue_eq_expect prior _ v μ
      fun s h ↦ (posterior_splittingSignal prior w μ hsplit s h).symm, signalLaw_splittingSignal]

/-- **Affine majorant bound.** If `v` lies below the expectation of a fixed state payoff `c`
under every belief, then no signal gives the sender more than the prior expectation of `c`. -/
theorem senderValue_le_of_le_expect (prior : FinDist Ω) (π : Ω → FinDist S)
    (v : FinDist Ω → ℝ) (c : Ω → ℝ) (hv : ∀ μ, v μ ≤ μ.expect c) :
    senderValue prior π v ≤ prior.expect c := by
  have hsplit := isSplitting_posterior prior π (posteriorOrPrior prior π)
    fun s h ↦ posteriorOrPrior_eq prior π s h
  rw [senderValue_eq_expect prior π v _ fun s h ↦ posteriorOrPrior_eq prior π s h]
  calc
    _ ≤ (signalLaw prior π).expect fun s ↦ (posteriorOrPrior prior π s).expect c :=
      expect_mono _ _ _ fun s ↦ hv _
    _ = prior.expect c := by rw [← expect_finMixture, hsplit]

/-! ## Recommendations and obedience -/

variable {A : Type*} [Fintype A]

/-- The receiver's decision problem in state `ω`, as a one-player strategic game. -/
def receiverGame (u : Ω → A → ℝ) (ω : Ω) : StrategicGame Unit (fun _ ↦ A) ℝ where
  payoff _ a := u ω (a ())

/-- The receiver has no private information besides the recommendation. -/
def noSignal : Ω → FinDist (Unit → Unit) :=
  fun _ ↦ FinDist.pure fun _ ↦ ()

/-- A recommendation kernel, as a Bayes correlated decision rule for the one-player game. -/
def recommendationRule (ρ : Ω → FinDist A) : Ω → (Unit → Unit) → FinDist (Unit → A) :=
  fun ω _ ↦ ⟨fun a ↦ (ρ ω).pmf (a ()), fun a ↦ (ρ ω).nonneg _, by
    rw [← (ρ ω).sum_one]
    exact Fintype.sum_equiv (Equiv.funUnique Unit A) _ _ fun _ ↦ rfl⟩

/-- The weighted obedience slack of a recommendation is the joint-weighted payoff difference. -/
theorem obedienceSlack_recommendationRule (prior : FinDist Ω) (u : Ω → A → ℝ)
    (ρ : Ω → FinDist A) (r b : A) :
    BayesCorrelated.obedienceSlack (receiverGame u) prior noSignal (recommendationRule ρ)
        () () r b =
      ∑ ω, prior.pmf ω * (ρ ω).pmf r * (u ω r - u ω b) := by
  classical
  rw [BayesCorrelated.obedienceSlack_eq_expect, expect_eq_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [noSignal, expect_pure, expect_eq_sum,
    ← Fintype.sum_equiv (Equiv.funUnique Unit A).symm _ _ fun _ ↦ rfl]
  simp only [Equiv.funUnique_symm_apply, recommendationRule, receiverGame, true_and,
    Function.update_self, uniqueElim_const, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ r]
  simp only [Finset.mem_univ, ite_true, mul_assoc]
  rfl

/-- **Obedience is posterior optimality.** Following a recommendation kernel is obedient for a
single receiver without other information exactly when every recommendation sent with positive
probability maximizes expected utility under its posterior. -/
theorem isObedient_iff_posterior (prior : FinDist Ω) (u : Ω → A → ℝ) (ρ : Ω → FinDist A) :
    BayesCorrelated.IsObedient (receiverGame u) prior noSignal (recommendationRule ρ) ↔
      ∀ r (h : 0 < (signalLaw prior ρ).pmf r) b,
        (posterior prior ρ r h).expect (fun ω ↦ u ω b) ≤
          (posterior prior ρ r h).expect (fun ω ↦ u ω r) := by
  have hslack : ∀ r b, (h : 0 < (signalLaw prior ρ).pmf r) →
      BayesCorrelated.obedienceSlack (receiverGame u) prior noSignal (recommendationRule ρ)
          () () r b =
        (signalLaw prior ρ).pmf r * ((posterior prior ρ r h).expect (fun ω ↦ u ω r) -
          (posterior prior ρ r h).expect (fun ω ↦ u ω b)) := by
    intro r b h
    rw [obedienceSlack_recommendationRule, ← FinDist.expect_sub, signalLaw_mul_expect_posterior]
  constructor
  · intro hob r h b
    have := hob () () r b
    rw [hslack r b h, mul_nonneg_iff_of_pos_left h, sub_nonneg] at this
    exact this
  · intro hpost i s r b
    rcases ((signalLaw prior ρ).nonneg r).lt_or_eq with h | h
    · rw [hslack r b h]
      exact mul_nonneg h.le (sub_nonneg.mpr (hpost r h b))
    · rw [obedienceSlack_recommendationRule]
      refine Finset.sum_nonneg fun ω _ ↦ ?_
      rw [prior_mul_eq_zero_of_signalLaw_eq_zero h.symm, zero_mul]

end MathEconLib.GameTheory.Persuasion
