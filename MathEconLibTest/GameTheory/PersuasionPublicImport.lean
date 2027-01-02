/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

import MathEconLib

/-!
# Public import for finite Bayesian persuasion

Pin the exported posterior, splitting and sender-payoff interface, and the obedience bridge to
finite Bayes correlated equilibrium.
-/

open MathEconLib.Probability MathEconLib.Probability.FinDist MathEconLib.GameTheory
open MathEconLib.GameTheory.Persuasion

namespace MathEconLibTest.GameTheory.Persuasion

variable {Ω S A : Type*} [Fintype Ω] [Fintype S] [Fintype A]
  (prior : FinDist Ω) (π : Ω → FinDist S) (w : FinDist S) (μ : S → FinDist Ω)

example (s : S) (h : 0 < (signalLaw prior π).pmf s) (ω : Ω) :
    (posterior prior π s h).pmf ω = prior.pmf ω * (π ω).pmf s / (signalLaw prior π).pmf s :=
  posterior_pmf prior π s h ω

example : IsSplitting prior w μ ↔ finMixture w μ = prior := Iff.rfl

example (hμ : ∀ s (h : 0 < (signalLaw prior π).pmf s), μ s = posterior prior π s h) :
    IsSplitting prior (signalLaw prior π) μ :=
  isSplitting_posterior prior π μ hμ

example : IsSplitting prior w μ ↔ ∃ π : Ω → FinDist S, signalLaw prior π = w ∧
    ∀ s (h : 0 < (signalLaw prior π).pmf s), posterior prior π s h = μ s :=
  isSplitting_iff_exists_signal prior w μ

example (hμ : ∀ s (h : 0 < (signalLaw prior π).pmf s), μ s = posterior prior π s h) {ω : Ω}
    (hω : prior.pmf ω ≠ 0) :
    splittingSignal prior (signalLaw prior π) μ (isSplitting_posterior prior π μ hμ) ω = π ω :=
  splittingSignal_posterior prior π μ hμ hω

example (hμ : ∀ s (h : 0 < (signalLaw prior π).pmf s), μ s = posterior prior π s h)
    (hprior : ∀ ω, prior.pmf ω ≠ 0) :
    splittingSignal prior (signalLaw prior π) μ (isSplitting_posterior prior π μ hμ) = π :=
  splittingSignal_posterior_eq prior π μ hμ hprior

example [DecidableEq S] {V : Type*} [AddCommMonoid V] [Module ℝ V] (s : S)
    (h : 0 < (signalLaw prior π).pmf s) (h' : 0 < (jointLaw prior π).probEvent {x | x.2 = s})
    (f : Ω → V) :
    (posterior prior π s h).expect f =
      ((jointLaw prior π).conditionalOn {x | x.2 = s} h').expect fun x ↦ f x.1 :=
  expect_posterior prior π s h h' f

example (v : FinDist Ω → ℝ) (x : ℝ) :
    (∃ π : Ω → FinDist S, senderValue prior π v = x) ↔
      ∃ (w : FinDist S) (μ : S → FinDist Ω),
        IsSplitting prior w μ ∧ (w.expect fun s ↦ v (μ s)) = x :=
  exists_senderValue_eq_iff prior v x

example (v : FinDist Ω → ℝ) (c : Ω → ℝ) (hv : ∀ μ, v μ ≤ μ.expect c) :
    senderValue prior π v ≤ prior.expect c :=
  senderValue_le_of_le_expect prior π v c hv

example (u : Ω → A → ℝ) (ρ : Ω → FinDist A) :
    BayesCorrelated.IsObedient (receiverGame u) prior noSignal (recommendationRule ρ) ↔
      ∀ r (h : 0 < (signalLaw prior ρ).pmf r) b,
        (posterior prior ρ r h).expect (fun ω ↦ u ω b) ≤
          (posterior prior ρ r h).expect (fun ω ↦ u ω r) :=
  isObedient_iff_posterior prior u ρ

end MathEconLibTest.GameTheory.Persuasion
