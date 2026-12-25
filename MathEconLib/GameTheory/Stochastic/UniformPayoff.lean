/-
Copyright (c) 2026 Yannik Ole Schiffner, Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner, Elazar Gershuni
-/
module

public import MathEconLib.GameTheory.Stochastic.Payoffs

/-!
# Uniform equilibrium payoffs

A uniform equilibrium payoff assigns to each initial state a payoff vector that the players can
approximately sustain without knowing how long the game lasts or how patient they are. For every
tolerance `ε`, a single profile works in all sufficiently long games and for all sufficiently small
discounting weights: it pays every player within `ε` of the target, and no player can gain more
than `ε` by changing their own strategy.

The order of the choices matters.

* The target is fixed before `ε`.
* The profile, the horizon cutoff and the discounting cutoff may depend on `ε`. They work for every
  initial state, player and deviation.
* A deviation may replace the player's entire strategy, and may depend on the horizon or the
  discounting weight.

This file only states the definition. It makes no claim that such payoffs exist, and the definition
does not ask for exact equilibrium or for credible punishments.

## Main definitions

* `Game.evaluated`: The strategic game whose actions are complete behavioral strategies, for a
  fixed evaluation and initial state.
* `Game.Delivers`: A profile pays close to a target and is an approximate Nash equilibrium of
  `Game.evaluated` from every initial state.
* `Game.IsUniformEquilibriumPayoff`: Targets delivered to every accuracy by a profile that does not
  depend on the horizon or the discounting weight.

`Game.delivers_iff` writes the conditions out as inequalities.

## References

* Jean-François Mertens and Abraham Neyman (1981), *Stochastic games*, International Journal of
  Game Theory 10, 53–66. Source of the uniform approach, for two-player zero-sum games.
  [DOI: 10.1007/BF01769259](https://doi.org/10.1007/BF01769259).
* Sylvain Sorin (1986), *Asymptotic Properties of a Non-Zero Sum Stochastic Game*, International
  Journal of Game Theory 15(2), 101–107. Equation (1) in §II defines the set of these payoffs for
  a two-player game, a fixed initial state and long averages, bounding deviations by the target.
  [DOI: 10.1007/BF01770978](https://doi.org/10.1007/BF01770978).
* Eilon Solan (2022), *A Course in Stochastic Game Theory*, Cambridge University Press.
  Definitions 9.3 and 9.6 in the [author's version](https://www.math.tau.ac.il/~eilons/book.pdf)
  define uniform `ε`-equilibria and these payoffs for finitely many players, with both evaluations.
  [DOI: 10.1017/9781009029704](https://doi.org/10.1017/9781009029704).
* Yannik Ole Schiffner (2026), *Uniform equilibrium in finite stochastic games*, §1.
  [DOI: 10.5281/zenodo.25498111](https://doi.org/10.5281/zenodo.25498111). The Lean
  statement is adapted from the paper's
  [`Statement.lean`](https://github.com/yannikoleschiffner-afk/uniform-equilibrium-lean/blob/d6477649313542ebe722899ced3696ddeeeffc1b/uniform-equilibrium/Statement.lean),
  without its normalization of rewards to `[-1, 1]`.

## Tags

finite stochastic games, uniform equilibrium payoff, approximate equilibrium
-/

@[expose] public noncomputable section

namespace MathEconLib.GameTheory.Stochastic.Game

variable {I : Type*} {S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type*} [∀ s i, Fintype (A s i)] (G : Game A)

/-- The strategic game in which each player chooses a complete behavioral strategy, and payoffs
evaluate the expected rewards from initial state `s` by `E`. -/
def evaluated (E : (ℕ → ℝ) → ℝ) (s : S) : StrategicGame I (Strategy A) ℝ where
  payoff i σ := E (G.stream s σ i)

/-- From every initial state, `σ` pays every player within `ε` of the target `v`, and no player can
gain more than `ε` by changing their own strategy. -/
def Delivers (E : (ℕ → ℝ) → ℝ) (v : S → I → ℝ) (ε : ℝ) (σ : Profile A) : Prop :=
  ∀ s, (∀ i, |E (G.stream s σ i) - v s i| ≤ ε) ∧
    (G.evaluated E s).nashProblem.IsEquilibriumWith (fun _ x y ↦ x ≤ y + ε) σ

/-- The conditions of `Delivers` as inequalities. -/
theorem delivers_iff (E : (ℕ → ℝ) → ℝ) (v : S → I → ℝ) (ε : ℝ) (σ : Profile A) :
    G.Delivers E v ε σ ↔ ∀ s i, |E (G.stream s σ i) - v s i| ≤ ε ∧
      ∀ τ : Strategy A i, E (G.stream s (Function.update σ i τ) i) ≤ E (G.stream s σ i) + ε := by
  constructor
  · exact fun h s i ↦ ⟨(h s).1 i, fun τ ↦ (h s).2.deviation_le i _ ⟨τ, rfl⟩⟩
  · refine fun h s ↦ ⟨fun i ↦ (h s i).1, trivial, ?_⟩
    rintro i _ ⟨τ, rfl⟩
    exact (h s i).2 τ

/-- A target `v` is a uniform equilibrium payoff if, for every `ε > 0`, one profile delivers `v`
within `ε` for the average over every horizon `n ≥ N` and for the discounted sum with every
first-stage weight `0 < l ≤ l₀`. The cutoffs `N` and `l₀` may depend on `ε`
(Solan 2022, Definition 9.6). -/
def IsUniformEquilibriumPayoff (v : S → I → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (σ : Profile A) (N : ℕ) (l₀ : ℝ), 0 < N ∧ 0 < l₀ ∧ l₀ < 1 ∧
    (∀ n ≥ N, G.Delivers (fun x ↦ average x n) v ε σ) ∧
    (∀ l : ℝ, 0 < l → l ≤ l₀ → G.Delivers (fun x ↦ discounted x l) v ε σ)

end MathEconLib.GameTheory.Stochastic.Game
