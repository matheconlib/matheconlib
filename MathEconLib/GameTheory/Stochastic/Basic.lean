/-
Copyright (c) 2026 Yannik Ole Schiffner, Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner, Elazar Gershuni
-/
module

public import MathEconLib.GameTheory.Strategic.Basic
public import MathEconLib.Probability.FinDist.Basic

/-!
# Finite stochastic games

At each stage the players observe the current state and simultaneously choose actions. The state
and the joint action determine every player's reward and the distribution of the next state.
The available actions may depend on the state and the player.

`A s i` is meant to be the type of actions that player `i` really has in state `s`. An action that
is missing in a state should not be replaced by a copy of another one. The chosen actions are
public, so the players can use such copies to randomize together, and this can create new uniform
equilibrium payoffs
([average-payoff example from a fixed initial state](https://github.com/elazarg/UniformEquilibrium/blob/22f6ed14afb62eac34b679ada02b63fae9869693/UniformEquilibrium/Diagnostics/Uniform/PaddedDuplicateLotterySeparation.lean#L1119-L1161)).

Rewards keep their original units, and `Game` does not carry a bound on them. With finitely many
states, players and actions, the reward tables always have one, so results that need a bound can
derive it.

## Main definitions

* `JointAction`: One action for each player at a given state.
* `Game`: Transition distributions and a strategic game of current rewards at each state.

## References

* Lloyd S. Shapley (1953), *Stochastic Games*, Proceedings of the National Academy of Sciences
  39(10), 1095–1100. [DOI: 10.1073/pnas.39.10.1095](https://doi.org/10.1073/pnas.39.10.1095).
* Yannik Ole Schiffner (2026), *Uniform equilibrium in finite stochastic games*, §1.
  [DOI: 10.5281/zenodo.25498111](https://doi.org/10.5281/zenodo.25498111). Adapted from
  [`Game.lean`](https://github.com/yannikoleschiffner-afk/uniform-equilibrium-lean/blob/d6477649313542ebe722899ced3696ddeeeffc1b/lean/UniformEquilibrium/Game.lean)
  in the paper's Lean library, with `FinDist` and `StrategicGame` in place of its own types and
  without its reward bound.

## Tags

finite stochastic games, transition probabilities, stage games
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.GameTheory.Stochastic

variable {I : Type*} {S : Type*} [Fintype S]

/-- One simultaneous choice of available actions, one for each player, at state `s`. -/
abbrev JointAction (A : S → I → Type*) (s : S) := ∀ i, A s i

/-- A stochastic game with finitely many states and any number of players (Schiffner 2026, §1).
Rewards are arbitrary real numbers. At state `s`, player `i` chooses from `A s i`. -/
structure Game (A : S → I → Type*) where
  /-- Distribution of the next state, given the current state and joint action. -/
  transition : ∀ s, JointAction A s → FinDist S
  /-- Rewards of the current stage. If rewards are random, these are their conditional
  expectations given the state and joint action. Histories do not record realized rewards, so
  strategies cannot depend on them. -/
  stageGame : ∀ s, StrategicGame I (A s) ℝ

end MathEconLib.GameTheory.Stochastic
