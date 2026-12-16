/-
Copyright (c) 2026 Jingyuan Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingyuan Li
-/
module

public import MathEconLib

/-!
# Finite and measurable interim payoffs: API pins and regression

This client imports only the public `MathEconLib` umbrella. It pins the exact statements of the
belief identification at positive-mass own types and of the finite-to-measurable interim-payoff
bridges, with independent universes for players, types, actions, and payoffs.

The regression puts two opponent profiles in one positive-mass own-type fiber and pays player
`true` the opponent's type. The conditional payoff at that type is `1/2`, while the fiber sum
before normalization and the ex-ante payoff are both `1/4`. The measurable interim payoff is
`1/2` under every selected version of conditional beliefs. Independently of the bridge,
`integral_finDistBeliefs` computes the same value `1/2` under `finDistBeliefs` as a finite
expectation under `condBelief`.
-/

@[expose] public noncomputable section

open Function MeasureTheory MathEconLib.GameTheory MathEconLib.Probability BayesianPrior

universe uI uT uA uV

namespace MathEconLibTest.FiniteBayesianInterim

/-! ## API pins -/

/-- At a positive-mass own type, every selected belief is the conditioned prior projected to
opponents' types. -/
example {I : Type uI} {Θ : I → Type uT} [∀ i, MeasurableSpace (Θ i)]
    {μ : Measure (∀ i, Θ i)} [IsFiniteMeasure μ] (B : ConditionalBeliefs μ) (i : I)
    [MeasurableSingletonClass (Θ i)] {t : Θ i} (ht : μ {θ | θ i = t} ≠ 0) :
    B.opponents i t = (ProbabilityTheory.cond μ {θ | θ i = t}).map (drop i) :=
  B.opponents_eq_map_cond i ht

section Pins

variable {I : Type uI} {Θ : I → Type uT} {A : I → Type uA} {V : Type uV}
  [Fintype I] [DecidableEq I] [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)]
  [∀ i, MeasurableSpace (Θ i)] [∀ i, MeasurableSingletonClass (Θ i)] [∀ i, MeasurableSpace (A i)]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  (G : BayesianGame I Θ A V) (d : FinDist (∀ i, Θ i)) (B : ConditionalBeliefs d.toMeasure)

example (i : I) (t : Θ i) (a : A i) (s : G.PureStrategy) (hpos : 0 < d.marginalD i t) :
    G.interimPayoffActionFin d i t a s =
      G.interimPayoffAction d.toMeasure B i t a (G.toMeasurableStrategy s) :=
  G.interimPayoffActionFin_eq_interimPayoffAction d B i t a s hpos

example (i : I) (t : Θ i) (s : G.PureStrategy) (hpos : 0 < d.marginalD i t) :
    G.interimPayoffFin d i t s = G.interimPayoff d.toMeasure B i t (G.toMeasurableStrategy s) :=
  G.interimPayoffFin_eq_interimPayoff d B i t s hpos

end Pins

/-! ## Two opponent profiles in one positive fiber -/

/-- Each of the two players has two types. -/
abbrev Theta : Bool → Type := fun _ => Fin 2

/-- Actions do not affect payoffs. -/
abbrev Action : Bool → Type := fun _ => Unit

/-- The profile in which player `true` has type `own` and player `false` has type `opp`. -/
def prof (own opp : Fin 2) : ∀ i, Theta i := fun i => if i then own else opp

/-- Every player is paid the type of player `false`. -/
def game : BayesianGame Bool Theta Action ℝ where
  payoff _ _ θ := ((θ false).val : ℝ)

/-- The only strategy profile. -/
def strategy : game.PureStrategy := fun _ _ => ()

/-- The weight `1/2`. -/
noncomputable def halfWeight : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Mass `1/2` on own type `1`, and mass `1/4` on each opponent type within own type `0`. -/
noncomputable def prior : FinDist (∀ i, Theta i) :=
  FinDist.mixture halfWeight (FinDist.pure (prof 1 0))
    (FinDist.mixture halfWeight (FinDist.pure (prof 0 0)) (FinDist.pure (prof 0 1)))

/-- Player `true`'s own type `0` has marginal mass `1/2`. -/
lemma prior_marginalD_zero : prior.marginalD true 0 = 1 / 2 := by
  have hmix : ∀ d₁ d₂ : FinDist (∀ i, Theta i),
      (FinDist.mixture halfWeight d₁ d₂).marginalD true 0 =
        1 / 2 * d₁.marginalD true 0 + 1 / 2 * d₂.marginalD true 0 := by
    intro d₁ d₂
    simp only [FinDist.marginalD, ← FinDist.pmf_eq_coe, FinDist.mixture_pmf,
      Finset.sum_add_distrib, ← Finset.mul_sum, halfWeight]
    norm_num
  rw [prior, hmix, hmix]
  simp [prof]
  norm_num

/-- Before normalization, the payoff restricted to the own-type fiber has expectation `1/4`. -/
lemma expect_fiber_zero :
    prior.expect (fun θ => if θ true = 0 then game.payoff true (game.actionProfile strategy θ) θ
      else 0) = 1 / 4 := by
  simp [prior, halfWeight, FinDist.expect_mixture, FinDist.expect_pure, prof, game]
  norm_num

/-- The ex-ante payoff of player `true` is also `1/4`. -/
example : game.exAntePayoffFin prior true strategy = 1 / 4 := by
  simp [BayesianGame.exAntePayoffFin, prior, halfWeight, FinDist.expect_mixture,
    FinDist.expect_pure, prof, game]
  norm_num

/-- Conditioned on own type `0`, player `true` averages the two opponent types and earns `1/2`. -/
theorem interimPayoffFin_zero : game.interimPayoffFin prior true 0 strategy = 1 / 2 := by
  have hpos : 0 < prior.marginalD true 0 := by
    rw [prior_marginalD_zero]
    norm_num
  -- On a positive fiber, `conditionalOn` is `conditionalOnOrSelf` by definition.
  have hinterim : game.interimPayoffFin prior true 0 strategy =
      (prior.conditionalOnOrSelf {θ | θ true = 0}).expect
        (fun θ => game.payoff true (game.actionProfile strategy θ) θ) :=
    game.interimPayoffFin_eq_expect_conditionalOn prior true 0 strategy hpos
  have hweighted := prior.marginalD_smul_expect_conditionalOnOrSelf true 0
    (fun θ => game.payoff true (game.actionProfile strategy θ) θ)
  rw [← hinterim, prior_marginalD_zero, expect_fiber_zero, smul_eq_mul] at hweighted
  linarith

/-- **Measurable interim payoff under any beliefs.** At the positive own type, every selected
version of conditional beliefs gives the conditional payoff `1/2` for the same action. -/
example (B : ConditionalBeliefs prior.toMeasure) :
    game.interimPayoffAction prior.toMeasure B true 0 () (game.toMeasurableStrategy strategy) =
      1 / 2 := by
  rw [← game.interimPayoffActionFin_eq_interimPayoffAction prior B true 0 () strategy
      (by rw [prior_marginalD_zero]; norm_num),
    ← interimPayoffFin_zero, game.interimPayoffFin_eq_interimPayoffActionFin]

/-- **Independent check under `finDistBeliefs`.** Without the payoff bridge, the measurable
interim payoff under the finite-prior beliefs is a finite expectation under `condBelief`. The two
opponent profiles in the fiber have belief `1/2` each and payoffs `0` and `1`. -/
example :
    game.interimPayoffAction prior.toMeasure (finDistBeliefs prior) true 0 ()
      (game.toMeasurableStrategy strategy) = 1 / 2 := by
  have hpos : 0 < prior.marginalD true 0 := by
    rw [prior_marginalD_zero]
    norm_num
  -- Opponent-profile sums at own type `0` are the fiber-restricted profile sum.
  have hfiber : ∑ θo, prior (insert true 0 θo) *
      game.interimPayoffActionIntegrand true 0 () (game.toMeasurableStrategy strategy) θo =
        1 / 4 := by
    rw [← expect_fiber_zero, FinDist.expect_eq_sum, sum_eq_sum_insert true,
      Finset.sum_eq_single (0 : Fin 2)]
    · refine Finset.sum_congr rfl fun θo _ => ?_
      rw [FinDist.pmf_eq_coe, insert_self, ite_eq_left rfl, smul_eq_mul]
      rfl
    · intro t _ ht
      refine Finset.sum_eq_zero fun θo _ => ?_
      rw [insert_self, ite_eq_right ht, smul_zero]
    · simp
  unfold BayesianGame.interimPayoffAction
  rw [integral_finDistBeliefs, FinDist.expect_eq_sum]
  simp_rw [FinDist.pmf_eq_coe, condBelief_apply_eq_div prior true 0 hpos, prior_marginalD_zero,
    smul_eq_mul, div_mul_eq_mul_div]
  rw [← Finset.sum_div, hfiber]
  norm_num

/-- The prescribed measurable interim payoff is `1/2` under any selected beliefs. -/
example (B : ConditionalBeliefs prior.toMeasure) :
    game.interimPayoff prior.toMeasure B true 0 (game.toMeasurableStrategy strategy) = 1 / 2 := by
  rw [← game.interimPayoffFin_eq_interimPayoff prior B true 0 strategy
      (by rw [prior_marginalD_zero]; norm_num), interimPayoffFin_zero]

end MathEconLibTest.FiniteBayesianInterim
