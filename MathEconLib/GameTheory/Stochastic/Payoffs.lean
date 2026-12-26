/-
Copyright (c) 2026 Yannik Ole Schiffner, Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner, Elazar Gershuni
-/
module

public import MathEconLib.GameTheory.Stochastic.PublicStepLaw
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Expected rewards and payoff evaluations in stochastic games

A profile and an initial state give each player a stream of expected rewards, one for each date.
Dates start at zero. The expected reward at a date is a recursion over the next joint action and
state, so each one is a finite sum and no distribution over infinite plays is needed.

The evaluations `average` and `discounted` turn a stream into a payoff. They are functions of
the stream alone, so comparisons between them do not involve the game.

## Main definitions

* `Game.stage`: Expected reward a given number of stages after a history.
* `Game.stage_succ_eq_expect_publicStepLaw`: One step of the recursion over the public step law.
* `Game.stream`: Expected rewards by date from an initial state.
* `average`: Mean of the first `n` terms.
* `discounted`: Normalized discounted sum. The parameter `l` is the weight of the first stage, so
  the discount factor is `1 - l` and smaller `l` means more patience.

## References

* Lloyd S. Shapley (1953), *Stochastic Games*, Proceedings of the National Academy of Sciences
  39(10), 1095–1100. [DOI: 10.1073/pnas.39.10.1095](https://doi.org/10.1073/pnas.39.10.1095).
* Yannik Ole Schiffner (2026), *Uniform equilibrium in finite stochastic games*, §1.
  [DOI: 10.5281/zenodo.25498111](https://doi.org/10.5281/zenodo.25498111). Adapted from
  [`Game.lean`](https://github.com/yannikoleschiffner-afk/uniform-equilibrium-lean/blob/d6477649313542ebe722899ced3696ddeeeffc1b/lean/UniformEquilibrium/Game.lean)
  and [`Abel.lean`](https://github.com/yannikoleschiffner-afk/uniform-equilibrium-lean/blob/d6477649313542ebe722899ced3696ddeeeffc1b/lean/UniformEquilibrium/Abel.lean)
  in the paper's Lean library, where the evaluations are called `avg` and `disc`.

## Tags

finite stochastic games, expected rewards, average payoffs, discounted payoffs
-/

@[expose] public noncomputable section

open MathEconLib.Probability

namespace MathEconLib.GameTheory.Stochastic

/-- Average of the first `n` terms, for `0 < n`. It is zero at `n = 0` by convention. -/
def average (x : ℕ → ℝ) (n : ℕ) : ℝ := (∑ t ∈ Finset.range n, x t) / n

/-- Discounted sum normalized so that the weights add up to one, for `0 < l ≤ 1`. The first term
has weight `l`. The series converges for bounded `x` and such `l`; if it does not converge
unconditionally, the value is zero by convention. -/
def discounted (x : ℕ → ℝ) (l : ℝ) : ℝ := ∑' t : ℕ, l * (1 - l) ^ t * x t

namespace Game

variable {I : Type*} {S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type*} [∀ s i, Fintype (A s i)] (G : Game A)

/-- Player `i`'s expected reward `t` stages from now, after history `h` in current state `s`.
At `t = 0` it is the reward of the current stage. -/
def stage (σ : Profile A) (i : I) : ℕ → History A → S → ℝ
  | 0, h, s => (jointLaw σ h s).expect ((G.stageGame s).payoff i)
  | t + 1, h, s => (jointLaw σ h s).expect fun a ↦
      (G.transition s a).expect fun s' ↦ stage σ i t (⟨s, a⟩ :: h) s'

/-- The reward from one stage further ahead is the expectation of the continuation over the
realized joint action and next state. -/
theorem stage_succ_eq_expect_publicStepLaw (σ : Profile A) (i : I) (t : ℕ) (h : History A)
    (s : S) :
    G.stage σ i (t + 1) h s =
      (G.publicStepLaw σ h s).expect fun (a, s') ↦ G.stage σ i t (⟨s, a⟩ :: h) s' := by
  rw [expect_publicStepLaw]
  rfl

/-- Player `i`'s expected reward at each date when play starts in state `s`. -/
def stream (s : S) (σ : Profile A) (i : I) (t : ℕ) : ℝ := G.stage σ i t [] s

end Game

end MathEconLib.GameTheory.Stochastic
