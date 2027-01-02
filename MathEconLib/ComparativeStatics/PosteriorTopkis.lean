/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ComparativeStatics.Topkis
public import MathEconLib.Probability.FinDist.StochasticDominance
import Mathlib.Tactic.Linarith

/-!
# Posterior monotone comparative statics

Under a stochastically higher posterior, the expected gain from a larger
action rises if the gain is increasing in the economic state. Pointwise
supermodularity in actions is preserved by posterior expectation. These
two facts feed the existing Topkis theorem, yielding strong-set monotonicity
and monotone extremal choices even with ties.

Stochastic dominance is imposed on the beliefs, not inferred merely from
a signal order or from Bayes' rule. Increasing differences are essential.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathEconLib.ComparativeStatics

open MathEconLib.Probability MeasureTheory Choice

variable {A Θ : Type*} [Fintype Θ]

/-- Expectation preserves statewise supermodularity of actions. -/
theorem posterior_expect_supermodular [Lattice A] (u : A → Θ → ℝ)
    (π : FinDist Θ)
    (hs : ∀ θ a b, u a θ + u b θ ≤ u (a ⊔ b) θ + u (a ⊓ b) θ)
    (a b : A) :
    π.expect (u a) + π.expect (u b) ≤
      π.expect (u (a ⊔ b)) + π.expect (u (a ⊓ b)) := by
  have h := π.expect_mono (fun θ => u a θ + u b θ)
    (fun θ => u (a ⊔ b) θ + u (a ⊓ b) θ) (fun θ => hs θ a b)
  change π.expect (u a + u b) ≤ π.expect (u (a ⊔ b) + u (a ⊓ b)) at h
  simpa only [FinDist.expect_add] using h

variable [Preorder Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ]

/-- A stochastically higher posterior increases the expected incremental
payoff precisely in the direction selected by increasing differences. -/
theorem posterior_expect_increasingDifferences [Preorder A] (u : A → Θ → ℝ)
    {π ρ : FinDist Θ} (hdom : StochasticLE π.toMeasure ρ.toMeasure)
    (hid : ∀ a b : A, a ≤ b → Monotone (fun θ => u b θ - u a θ))
    {a b : A} (hab : a ≤ b) :
    π.expect (u b) + ρ.expect (u a) ≤ ρ.expect (u b) + π.expect (u a) := by
  have h := FinDist.stochasticLE_toMeasure_iff_expect_le.mp hdom
    (fun θ => u b θ - u a θ) (hid a b hab)
  rw [FinDist.expect_sub, FinDist.expect_sub] at h
  linarith

/-- For a fixed action pair, increasing statewise gains are exactly the
condition for their expected difference to rise under every FOSD comparison.
Necessity already follows from point-mass posteriors. -/
theorem monotone_gain_iff_all_stochasticLE (u v : Θ → ℝ) :
    Monotone (fun θ => v θ - u θ) ↔
      ∀ π ρ : FinDist Θ, StochasticLE π.toMeasure ρ.toMeasure →
        π.expect v - π.expect u ≤ ρ.expect v - ρ.expect u := by
  constructor
  · intro h π ρ hp
    have he := FinDist.stochasticLE_toMeasure_iff_expect_le.mp hp _ h
    rwa [FinDist.expect_sub, FinDist.expect_sub] at he
  · intro h a b hab
    classical
    have hp : StochasticLE (FinDist.pure a).toMeasure (FinDist.pure b).toMeasure :=
      FinDist.stochasticLE_toMeasure_pure_iff.mpr hab
    simpa only [FinDist.expect_pure] using h _ _ hp

section OrderedSignals

variable {T : Type*} [Preorder T] [Lattice A]

/-- Bayes × Topkis: for ordered posterior beliefs and statewise increasing
differences and supermodularity, posterior-optimal action sets rise in the
strong set order, also allowing a rising feasible menu. -/
theorem strongSetLE_posterior_of_supermodular (u : A → Θ → ℝ) (π : T → FinDist Θ)
    (hd : ∀ s t, s ≤ t → StochasticLE (π s).toMeasure (π t).toMeasure)
    (hs : ∀ θ a b, u a θ + u b θ ≤ u (a ⊔ b) θ + u (a ⊓ b) θ)
    (hid : ∀ a b : A, a ≤ b → Monotone (fun θ => u b θ - u a θ))
    {s t : T} (hst : s ≤ t) {S S' : Set A} (hS : StrongSetLE S S') :
    StrongSetLE (ChoiceFunction.ofValue (fun a => (π s).expect (u a)) S)
      (ChoiceFunction.ofValue (fun a => (π t).expect (u a)) S') :=
  strongSetLE_ofValue_of_supermodular
    (f := fun a t => (π t).expect (u a))
    (fun t a b => posterior_expect_supermodular u (π t) hs a b)
    (fun _ _ s t hab hst => posterior_expect_increasingDifferences u (hd s t hst) hid hab)
    hst hS

/-- Greatest posterior-optimal actions are monotone whenever attained. -/
theorem greatest_posterior_optimal_le (u : A → Θ → ℝ) (π : T → FinDist Θ)
    (hd : ∀ s t, s ≤ t → StochasticLE (π s).toMeasure (π t).toMeasure)
    (hs : ∀ θ a b, u a θ + u b θ ≤ u (a ⊔ b) θ + u (a ⊓ b) θ)
    (hid : ∀ a b : A, a ≤ b → Monotone (fun θ => u b θ - u a θ))
    {s t : T} (hst : s ≤ t) {S S' : Set A} (hS : StrongSetLE S S')
    {a b : A}
    (ha : IsGreatest (ChoiceFunction.ofValue (fun x => (π s).expect (u x)) S) a)
    (hb : IsGreatest (ChoiceFunction.ofValue (fun x => (π t).expect (u x)) S') b) :
    a ≤ b := by
  have hh := strongSetLE_posterior_of_supermodular u π hd hs hid hst hS ha.1 hb.1
  exact le_trans le_sup_left (hb.2 hh.2)

/-- Least posterior-optimal actions also rise; uniqueness is unnecessary. -/
theorem least_posterior_optimal_le (u : A → Θ → ℝ) (π : T → FinDist Θ)
    (hd : ∀ s t, s ≤ t → StochasticLE (π s).toMeasure (π t).toMeasure)
    (hs : ∀ θ a b, u a θ + u b θ ≤ u (a ⊔ b) θ + u (a ⊓ b) θ)
    (hid : ∀ a b : A, a ≤ b → Monotone (fun θ => u b θ - u a θ))
    {s t : T} (hst : s ≤ t) {S S' : Set A} (hS : StrongSetLE S S')
    {a b : A}
    (ha : IsLeast (ChoiceFunction.ofValue (fun x => (π s).expect (u x)) S) a)
    (hb : IsLeast (ChoiceFunction.ofValue (fun x => (π t).expect (u x)) S') b) :
    a ≤ b := by
  have hh := strongSetLE_posterior_of_supermodular u π hd hs hid hst hS ha.1 hb.1
  exact le_trans (ha.2 hh.1) inf_le_right

end OrderedSignals

end MathEconLib.ComparativeStatics
