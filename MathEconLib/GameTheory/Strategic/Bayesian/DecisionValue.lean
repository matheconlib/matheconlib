/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLib.Decision.Information
public import MathEconLib.GameTheory.Strategic.Bayesian.Persuasion

/-!
# The receiver's value of information in Bayesian persuasion

At each posterior the receiver chooses an action that maximizes expected utility.
Evaluating the experiment at these optimized payoffs gives its Blackwell decision value.
The receiver's utility is written `u ω a` here and `u' a ω` in the decision API.

* `decisionValue_eq_senderValue` evaluates the same experiment using joint probabilities
  or posteriors. An unsent signal contributes zero in both calculations.
* `senderValue_receiverValue_garble_le` applies Blackwell monotonicity to this particular
  posterior objective. The sender may prefer a garbling when her objective differs.
* `isObedient_iff_rulePayoff_eq_decisionValue` characterizes obedience by whether following
  the recommendation attains the receiver's decision value. Ties are allowed.

## References

* David Blackwell (1953),
  [*Equivalent Comparisons of Experiments*](https://doi.org/10.1214/aoms/1177729032).
* Emir Kamenica and Matthew Gentzkow (2011),
  [*Bayesian Persuasion*](https://doi.org/10.1257/aer.101.6.2590), Section I.
-/

@[expose] public noncomputable section

namespace MathEconLib.GameTheory.Persuasion

open scoped BigOperators
open MathEconLib.Probability MathEconLib.Probability.FinDist

variable {Ω S A : Type*} [Fintype Ω] [Fintype S]

/-- At a signal of positive probability, the joint payoff contribution of action `a`
is its posterior expected utility times the probability of the signal. -/
theorem signalPayoff_eq_mul_expect_posterior (prior : FinDist Ω) (π : Ω → FinDist S)
    (u : Ω → A → ℝ) (s : S) (h : 0 < (signalLaw prior π).pmf s) (a : A) :
    Decision.signalPayoff prior π (fun b ω ↦ u ω b) s a =
      (signalLaw prior π).pmf s * (posterior prior π s h).expect (fun ω ↦ u ω a) :=
  (signalLaw_mul_expect_posterior prior π s h (fun ω ↦ u ω a)).symm

variable [Fintype A] [Nonempty A]

/-- The receiver's greatest expected utility at belief `μ`. All optimal actions give
this value, so specifying how the receiver breaks ties is unnecessary. -/
def receiverValue (u : Ω → A → ℝ) (μ : FinDist Ω) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a ↦ μ.expect (fun ω ↦ u ω a))

/-- The ex ante value of choosing an action after observing the signal is the expected
value of the receiver's posterior decision problem. No full-support assumption is needed. -/
theorem decisionValue_eq_senderValue (prior : FinDist Ω) (π : Ω → FinDist S)
    (u : Ω → A → ℝ) :
    Decision.decisionValue prior π (fun a ω ↦ u ω a) =
      senderValue prior π (receiverValue u) := by
  rw [Decision.decisionValue, senderValue]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs with h
  · let f : A → ℝ := fun a ↦ (posterior prior π s h).expect (fun ω ↦ u ω a)
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun a _ ↦ ?_
      rw [signalPayoff_eq_mul_expect_posterior prior π u s h a]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' f (Finset.mem_univ a)) h.le
    · obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
      change (signalLaw prior π).pmf s * Finset.univ.sup' Finset.univ_nonempty f ≤ _
      rw [hmax]
      exact (signalPayoff_eq_mul_expect_posterior prior π u s h a).symm.le.trans
        (Finset.le_sup' (Decision.signalPayoff prior π (fun b ω ↦ u ω b) s) ha)
  · have hz := le_antisymm (not_lt.mp h) ((signalLaw prior π).nonneg s)
    exact Finset.sup'_eq_of_forall _ _ fun a _ ↦
      Decision.signalPayoff_eq_zero_of_sum_eq_zero prior π (fun b ω ↦ u ω b) s a hz

/-- A state-independent garbling of the signal weakly lowers the receiver's expected
optimized payoff. This inequality need not hold for an arbitrary sender objective. -/
theorem senderValue_receiverValue_garble_le {T : Type*} [Fintype T]
    (prior : FinDist Ω) (π : Ω → FinDist S) (u : Ω → A → ℝ) (K : S → FinDist T) :
    senderValue prior (fun ω ↦ finMixture (π ω) K) (receiverValue u) ≤
      senderValue prior π (receiverValue u) := by
  rw [← decisionValue_eq_senderValue, ← decisionValue_eq_senderValue]
  exact Decision.decisionValue_garble_le prior π (fun a ω ↦ u ω a) K

/-- A direct recommendation is obedient exactly when the receiver can attain the full
value of the experiment by taking the recommended action. A deviation at an unsent
recommendation changes neither the obedience slack nor the expected payoff. -/
theorem isObedient_iff_rulePayoff_eq_decisionValue (prior : FinDist Ω) (u : Ω → A → ℝ)
    (ρ : Ω → FinDist A) :
    BayesCorrelated.IsObedient (receiverGame u) prior noSignal (recommendationRule ρ) ↔
      Decision.rulePayoff prior ρ (fun a ω ↦ u ω a) id =
        Decision.decisionValue prior ρ (fun a ω ↦ u ω a) := by
  let v := Decision.signalPayoff prior ρ (fun a ω ↦ u ω a)
  have slack (r b : A) :
      BayesCorrelated.obedienceSlack (receiverGame u) prior noSignal (recommendationRule ρ)
          () () r b = v r r - v r b := by
    rw [obedienceSlack_recommendationRule]
    simp only [v, Decision.signalPayoff, mul_sub, Finset.sum_sub_distrib]
  have hle (r : A) (_ : r ∈ Finset.univ) :
      v r r ≤ Finset.univ.sup' Finset.univ_nonempty (v r) :=
    Finset.le_sup' (v r) (Finset.mem_univ r)
  rw [Decision.rulePayoff_eq_sum, Decision.decisionValue]
  change _ ↔ (∑ r, v r r) = ∑ r, Finset.univ.sup' Finset.univ_nonempty (v r)
  rw [Finset.sum_eq_sum_iff_of_le hle]
  constructor
  · intro hob r hr
    refine le_antisymm (hle r hr) (Finset.sup'_le _ _ fun b _ ↦ ?_)
    have h := hob () () r b
    rw [slack] at h
    exact sub_nonneg.mp h
  · intro h i s r b
    rw [slack, sub_nonneg]
    exact (Finset.le_sup' (v r) (Finset.mem_univ b)).trans_eq (h r (Finset.mem_univ r)).symm

end MathEconLib.GameTheory.Persuasion
