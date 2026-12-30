/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.RationalInattention.Garbling

/-!
# A single experiment cost for the finite revealed-preference test

Experiments and the common action type live in the same universe. The cost
covers every finite signal alphabet, including direct action recommendations.

The proof first recovers supporting costs on the observed experiments from the cycle
inequalities. It extends them to arbitrary finite experiments and normalizes at a constant
experiment. This gives one rationalizing cost. It need not be unique or Shannon.

## References

Andrew Caplin and Mark Dean (2015), *Revealed Preference, Rational Inattention, and Costly
Information Acquisition*, American Economic Review 105(7), 2183–2203.
[DOI](https://doi.org/10.1257/aer.20140117). We use one prior and a common feasible action set.
-/

@[expose] public section

noncomputable section
open MathEconLib.Probability
namespace MathEconLib.Choice.RI

namespace Revealed
universe w
variable {Ω T : Type*} {J : Type w} [Fintype Ω] [Fintype J]

/-- A nonnegative, Blackwell-monotone experiment cost, free without information. -/
structure ExperimentCost (Ω : Type*) where
  /-- Cost of an experiment, given by its conditional signal distributions in each state. -/
  cost : {K : Type w} → [Fintype K] → (Ω → FinDist K) → ℝ
  /-- Acquiring information always costs weakly more than zero. -/
  nonneg : ∀ {K : Type w} [Fintype K] (e : Ω → FinDist K), 0 ≤ cost e
  /-- A signal with the same distribution in every state is free. -/
  free : ∀ {K : Type w} [Fintype K] (ν : FinDist K), cost (fun _ ↦ ν) = 0
  /-- Applying a state-independent randomization cannot raise the cost. -/
  garble : ∀ {K L : Type w} [Fintype K] [Fintype L]
    (e : Ω → FinDist K) (g : K → FinDist L), cost (fun ω ↦ (e ω).finMixture g) ≤ cost e

variable (μ : FinDist Ω) (u : T → Ω → J → ℝ) (p : T → Ω → FinDist J)

/-- Each observed direct rule weakly beats every finite experiment and randomized decision rule
after paying the same cost function. -/
def ImplementsAll (C : ExperimentCost.{w} Ω) : Prop :=
  ∀ {K : Type w} [Fintype K] (e : Ω → FinDist K) (q : K → FinDist J) (t : T),
    randomizedPayoff μ u e q id t - C.cost e ≤ observedPayoff μ u p t - C.cost (p t)

variable [Nonempty J] [Nonempty T]

/-- Extend the supporting costs and normalize at the uninformative experiment. -/
def menuCost [Fintype T] (c : T → ℝ) : ExperimentCost.{w} Ω where
  cost e := extendedCost μ u p c e - extendedCost μ u p c (fun _ ↦ μ)
  nonneg e := normalizedCost_nonneg μ u p c μ e
  free ν := normalizedCost_constant_zero μ u p c μ ν
  garble e g := shiftedCost_garbling_le μ u p c e g _

/-- No improving action switches and no improving attention cycles are necessary
and sufficient in this finite common-action formulation. -/
theorem caplin_dean [Finite T] :
    (∃ C : ExperimentCost.{w} Ω, ImplementsAll μ u p C) ↔ NIAS μ u p ∧ NIAC μ u p := by
  classical
  let := Fintype.ofFinite T
  rw [← exists_rationalizes_iff]
  constructor
  · rintro ⟨C, h⟩
    refine ⟨fun t ↦ C.cost (p t), ?_⟩
    intro t s r
    have he := h (p s) (fun j ↦ FinDist.pure (r j)) t
    rw [randomizedPayoff_pure] at he
    exact he
  · rintro ⟨c, hc⟩
    refine ⟨menuCost μ u p c, ?_⟩
    intro K _ e q t
    change randomizedPayoff μ u e q id t -
        (extendedCost μ u p c e - extendedCost μ u p c (fun _ ↦ μ)) ≤
      observedPayoff μ u p t -
        (extendedCost μ u p c (p t) - extendedCost μ u p c (fun _ ↦ μ))
    rw [extendedCost_observed μ u p c hc t]
    linarith only [extendedCost_deters_randomized μ u p c e q id t]

end Revealed

end MathEconLib.Choice.RI
