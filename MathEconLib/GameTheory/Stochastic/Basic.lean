/-
Copyright (c) 2026 Yannik Ole Schiffner, Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner, Elazar Gershuni
-/
module

public import MathEconLib.GameTheory.Strategic.Basic
public import MathEconLib.Probability.FinDist.Simplex

/-!
# Finite stochastic games and behavioral strategies

At each stage the players observe the current state and simultaneously choose actions. The state
and the joint action determine every player's reward and the distribution of the next state.
The available actions may depend on the state and the player. Everyone observes the realized joint
action, and players randomize independently given the public history.

`A s i` is meant to be the type of actions that player `i` really has in state `s`. An action that
is missing in a state should not be replaced by a copy of another one. The chosen actions are
public, so the players can use such copies to randomize together, and this can create new uniform
equilibrium payoffs
([average-payoff example from a fixed initial state](https://github.com/elazarg/UniformEquilibrium/blob/22f6ed14afb62eac34b679ada02b63fae9869693/UniformEquilibrium/Diagnostics/Uniform/PaddedDuplicateLotterySeparation.lean#L1119-L1161)).

Rewards keep their original units, and `Game` does not carry a bound on them. With finitely many
states, players and actions, the reward tables always have one, so results that need a bound can
derive it.

A history lists the completed stages, most recent first, and the current state is supplied
separately. Every finite list of stages is a history, including lists that the transitions make
impossible. Strategies must therefore be specified there too, but expected payoffs give those
histories weight zero when evaluating play from an initial state. This way a strategy can be built
or changed without proving that a history is reachable.

## Main definitions

* `JointAction`: One action for each player at a given state.
* `Game`: Transition distributions and a strategic game of current rewards at each state.
* `History`, `Strategy`, `Profile`: Public histories and behavioral strategies.
* `jointLaw`: The distribution of the joint action given a history and the current state.

A unilateral deviation from `σ` replaces player `i`'s entire strategy, as in
`Function.update σ i ρ`. By `deviation_iff`, these are exactly the profiles that agree with `σ` for
all other players.

## References

* Lloyd S. Shapley (1953), *Stochastic Games*, Proceedings of the National Academy of Sciences
  39(10), 1095–1100. [DOI: 10.1073/pnas.39.10.1095](https://doi.org/10.1073/pnas.39.10.1095).
* Yannik Ole Schiffner (2026), *Uniform equilibrium in finite stochastic games*, §1.
  [DOI: 10.5281/zenodo.25498111](https://doi.org/10.5281/zenodo.25498111). Adapted from
  [`Game.lean`](https://github.com/yannikoleschiffner-afk/uniform-equilibrium-lean/blob/d6477649313542ebe722899ced3696ddeeeffc1b/lean/UniformEquilibrium/Game.lean)
  in the paper's Lean library, with `FinDist` and `StrategicGame` in place of its own types and
  without its reward bound.

## Tags

finite stochastic games, transition probabilities, stage games, public histories,
behavioral strategies
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.GameTheory.Stochastic

variable {I : Type*} {S : Type*} [Fintype S]

/-- One simultaneous choice of available actions, one for each player, at state `s`. -/
abbrev JointAction (A : S → I → Type*) (s : S) := ∀ i, A s i

/-- A stochastic game with finitely many states (Schiffner 2026, §1). Rewards are arbitrary real
numbers. At state `s`, player `i` chooses from `A s i`. The player and action types may be infinite
here; the paper takes players, states and actions from nonempty finite sets. -/
structure Game (A : S → I → Type*) where
  /-- Distribution of the next state, given the current state and joint action. -/
  transition : ∀ s, JointAction A s → FinDist S
  /-- Rewards of the current stage. If rewards are random, these are their conditional
  expectations given the state and joint action. Histories do not record realized rewards, so
  strategies cannot depend on them. -/
  stageGame : ∀ s, StrategicGame I (A s) ℝ

section Strategies

variable (A : S → I → Type*)

/-- Completed stages, most recent first. Each records its state and joint action. The current state
is not included. -/
abbrev History := List (Σ s, JointAction A s)

variable [∀ s i, Fintype (A s i)]

/-- A behavioral strategy of player `i`: a distribution over available actions for every public
history and current state, including histories of probability zero. -/
abbrev Strategy (i : I) := History A → (s : S) → FinDist (A s i)

/-- One behavioral strategy for each player. -/
abbrev Profile := ∀ i, Strategy A i

end Strategies

variable {A : S → I → Type*} [∀ s i, Fintype (A s i)] [DecidableEq I]

/-- Distribution of the joint action after history `h` in state `s`. Players draw independently. -/
noncomputable def jointLaw [Fintype I] (σ : Profile A) (h : History A) (s : S) :
    FinDist (JointAction A s) :=
  FinDist.productD fun i ↦ σ i h s

omit [Fintype S] in
/-- A profile agrees with `σ` for all players other than `i` if and only if it replaces player
`i`'s strategy in `σ`. -/
theorem deviation_iff (σ τ : Profile A) (i : I) :
    (∀ j, j ≠ i → τ j = σ j) ↔ ∃ ρ : Strategy A i, τ = Function.update σ i ρ :=
  ⟨fun h ↦ ⟨τ i, Function.eq_update_iff.mpr ⟨rfl, h⟩⟩,
    fun ⟨_, h⟩ ↦ (Function.eq_update_iff.mp h).2⟩

end MathEconLib.GameTheory.Stochastic
