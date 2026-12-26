/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.GameTheory.Stochastic.Basic
public import MathEconLib.Probability.FinDist.Map

/-!
# The public one-step law of a stochastic game

Given a public history and current state, draw the joint action from the behavioral profile
and then a successor state from the game's transition row. The joint law retains the action
players observe before their next decision, even when two actions have the same transition row.

## Main definitions

* `Game.publicStepLaw`: The joint law of the realized action and successor state.

## Main statements

* `Game.expect_publicStepLaw`: Expectation under this law is the two nested finite expectations.
* `Game.map_fst_publicStepLaw`: The action marginal is the profile's joint action law.
* `Game.map_snd_publicStepLaw`: The state marginal mixes the transition rows over the action law.

## Tags

stochastic games, public histories, finite distributions
-/

@[expose] public noncomputable section

open MathEconLib.Probability

namespace MathEconLib.GameTheory.Stochastic.Game

variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type*} [∀ s i, Fintype (A s i)]

/-- The law of the publicly observed joint action and the next state, given the history and
current state. -/
def publicStepLaw (G : Game A) (σ : Profile A) (h : History A) (s : S) :
    FinDist (JointAction A s × S) := by
  classical
  exact (jointLaw σ h s).finMixture fun a ↦ (G.transition s a).map fun s' ↦ (a, s')

/-- Average first over successors conditional on the action, then over the action law. -/
theorem expect_publicStepLaw (G : Game A) (σ : Profile A) (h : History A) (s : S)
    (f : JointAction A s × S → ℝ) :
    (G.publicStepLaw σ h s).expect f =
      (jointLaw σ h s).expect (fun a ↦ (G.transition s a).expect fun s' ↦ f (a, s')) := by
  classical
  simp only [publicStepLaw, FinDist.expect_finMixture, FinDist.expect_map, Function.comp_def]

/-- Projecting to the realized action recovers the profile's joint action law. -/
theorem map_fst_publicStepLaw (G : Game A) (σ : Profile A) (h : History A) (s : S)
    [DecidableEq (JointAction A s)] : (G.publicStepLaw σ h s).map Prod.fst = jointLaw σ h s := by
  classical
  simp only [publicStepLaw, FinDist.map_eq_finMixture, FinDist.finMixture_assoc,
    FinDist.finMixture_pure_left, FinDist.finMixture_const, FinDist.finMixture_pure_right]

/-- The next-state marginal mixes the transition rows over the current joint action law. -/
theorem map_snd_publicStepLaw (G : Game A) (σ : Profile A) (h : History A) (s : S)
    [DecidableEq S] : (G.publicStepLaw σ h s).map Prod.snd =
      (jointLaw σ h s).finMixture (G.transition s) := by
  classical
  simp only [publicStepLaw, FinDist.map_eq_finMixture, FinDist.finMixture_assoc,
    FinDist.finMixture_pure_left, FinDist.finMixture_pure_right]

end MathEconLib.GameTheory.Stochastic.Game
