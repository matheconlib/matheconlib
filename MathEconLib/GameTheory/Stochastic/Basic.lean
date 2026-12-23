/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.GameTheory.Strategic.Mixed.Finite

/-!
# Finite stochastic games: Phase-1 definitions

Minimal definitions needed to state uniform equilibrium for finite stochastic games
(MathEconLib issue #856, Phase 1): a finite set of players, public states, finite
state-independent action sets, stage payoffs, and transition laws. Behavioral
strategies condition on the public history of past state/action-profile pairs and
the current state; stationary strategies condition only on the current state.
Finite-horizon expected total and average payoffs are defined by recursion on the
horizon, with independent action draws (`FinDist.productD`) at every stage.

This module states definitions and elementary unfolding lemmas only. It does not
state or prove the uniform equilibrium theorem; that is later phases of #856.
State-dependent action sets are deliberately deferred: they change the profile
type at every state and belong in a design step, not in the minimal interface.

## Main definitions

* `StochasticGame`: players, states, actions, stage payoffs, transitions.
* `StochasticGame.History`, `StochasticGame.BehavioralStrategy`,
  `StochasticGame.StrategyProfile`, `StochasticGame.StationaryStrategy`.
* `StochasticGame.deviate`: unilateral replacement of one player's strategy.
* `StochasticGame.expectedTotal`, `StochasticGame.expectedAverage`.
* `StochasticGame.IsEpsEquilibriumAt`, `StochasticGame.IsUniformEpsEquilibrium`.

## Main statements

* `StochasticGame.expectedTotal_zero`, `StochasticGame.expectedTotal_succ`:
  the payoff recursion.
* `StochasticGame.isUniformEpsEquilibrium_mono`: larger tolerance is weaker.

## References

* Shapley, L. S. (1953). Stochastic games. *Proceedings of the National Academy
  of Sciences* 39(10), 1095–1100.
* Mertens, J.-F. and Neyman, A. (1981). Stochastic games. *International Journal
  of Game Theory* 10, 53–66.

## Tags

stochastic games, behavioral strategies, uniform equilibrium, expected payoff
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.GameTheory

/-- A finite stochastic game: at each public state players choose actions
simultaneously, receive stage payoffs, and the next state is drawn from the
transition law. Action sets are state-independent in this minimal interface. -/
structure StochasticGame (I S : Type*) (A : I → Type*) [Fintype S] where
  /-- Stage payoff to each player at each state and action profile. -/
  payoff : I → S → (∀ i, A i) → ℝ
  /-- Transition law on next states at each state and action profile. -/
  transition : S → (∀ i, A i) → FinDist S

namespace StochasticGame

variable {I S : Type*} {A : I → Type*} [Fintype I] [Fintype S] [DecidableEq I]
  [∀ i, Fintype (A i)] (G : StochasticGame I S A)

/-- Public history: past state/action-profile pairs, most recent first. -/
abbrev History := List (S × ∀ i, A i)

/-- A behavioral strategy mixes over actions given the public history and the
current state. -/
abbrev BehavioralStrategy (i : I) := History (S := S) (A := A) → S → FinDist (A i)

/-- A profile of behavioral strategies, one per player. -/
abbrev StrategyProfile := ∀ i, BehavioralStrategy (S := S) (A := A) i

/-- A stationary strategy mixes over actions given only the current state. -/
abbrev StationaryStrategy (i : I) := S → FinDist (A i)

/-- A stationary strategy viewed as a behavioral strategy ignoring history. -/
def StationaryStrategy.toBehavioral {i : I} (τ : StationaryStrategy (S := S) (A := A) i) :
    BehavioralStrategy (S := S) (A := A) i :=
  fun _ s ↦ τ s

/-- The mixed action profile prescribed at a history and current state. -/
def mixedAt (_G : StochasticGame I S A) (σ : StrategyProfile (S := S) (A := A))
    (h : History (S := S) (A := A)) (s : S) :
    ∀ i, FinDist (A i) :=
  fun i ↦ σ i h s

/-- Unilateral deviation: replace player `i`'s strategy, keep all others. -/
def deviate (_G : StochasticGame I S A) (σ : StrategyProfile (S := S) (A := A)) (i : I)
    (τ : BehavioralStrategy (S := S) (A := A) i) : StrategyProfile (S := S) (A := A) :=
  Function.update σ i τ

/-- Expected total payoff over `n` stages from history `h` and state `s`,
by recursion on the horizon with independent action draws each stage. -/
noncomputable def expectedTotal (G : StochasticGame I S A) :
    ℕ → History (S := S) (A := A) → S →
    StrategyProfile (S := S) (A := A) → I → ℝ
  | 0, _, _, _, _ => 0
  | n + 1, h, s, σ, i =>
      (FinDist.productD (G.mixedAt σ h s)).expect fun a ↦
        G.payoff i s a +
          (G.transition s a).expect fun s' ↦
            G.expectedTotal n ((s, a) :: h) s' σ i

/-- Expected average payoff per stage over `n` stages from the initial state
with empty history. The zero-horizon average is `0` by convention. -/
noncomputable def expectedAverage (G : StochasticGame I S A) (n : ℕ) (s : S)
    (σ : StrategyProfile (S := S) (A := A)) (i : I) : ℝ :=
  G.expectedTotal n [] s σ i / n

/-- `σ` is an `ε`-equilibrium at horizon `n` from state `s`: no unilateral
deviation gains more than `ε` in expected average payoff. -/
def IsEpsEquilibriumAt (G : StochasticGame I S A) (ε : ℝ) (n : ℕ) (s : S)
    (σ : StrategyProfile (S := S) (A := A)) : Prop :=
  ∀ i τ, G.expectedAverage n s (G.deviate σ i τ) i ≤ G.expectedAverage n s σ i + ε

/-- `σ` is a uniform `ε`-equilibrium with target payoff vector `v` from state
`s` beyond horizon `N₀`: at every horizon `n ≥ N₀` it is an `ε`-equilibrium and
every player's expected average payoff is within `ε` of target. This is the
predicate whose satisfiability the uniform equilibrium theorem asserts; no
existence is claimed here. -/
def IsUniformEpsEquilibrium (G : StochasticGame I S A) (ε : ℝ) (N₀ : ℕ) (s : S)
    (σ : StrategyProfile (S := S) (A := A)) (v : I → ℝ) : Prop :=
  ∀ n ≥ N₀, G.IsEpsEquilibriumAt ε n s σ ∧
    ∀ i, |G.expectedAverage n s σ i - v i| ≤ ε


/-- Independent pure actions give the pure action profile. -/
lemma productD_pure_expect [∀ i, DecidableEq (A i)] {a : ∀ i, A i} (f : (∀ i, A i) → ℝ) :
    (FinDist.productD fun i ↦ FinDist.pure (a i)).expect f = f a := by
  rw [FinDist.expect_eq_sum]
  have hsingle : (∑ b, (FinDist.productD fun i ↦ FinDist.pure (a i)).pmf b • f b) =
      (FinDist.productD fun i ↦ FinDist.pure (a i)).pmf a • f a := by
    refine Finset.sum_eq_single a (fun b _ hb ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ a) h)
    have hex : ∃ i, b i ≠ a i := by
      by_contra hcon
      exact hb (funext fun i ↦ by by_contra hi; exact hcon ⟨i, hi⟩)
    obtain ⟨i, hi⟩ := hex
    change (∏ j, (FinDist.pure (a j)).pmf (b j)) • f b = 0
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    · simp
    · simp [Ne.symm hi]
  rw [hsingle]
  change (∏ j, (FinDist.pure (a j)).pmf (a j)) • f a = f a
  simp

/-- Zero stages pay zero. -/
@[simp] lemma expectedTotal_zero (h : History (S := S) (A := A)) (s : S)
    (σ : StrategyProfile (S := S) (A := A)) (i : I) :
    G.expectedTotal 0 h s σ i = 0 := rfl

/-- One stage unfolds to stage payoff plus expected continuation. -/
lemma expectedTotal_succ (n : ℕ) (h : History (S := S) (A := A)) (s : S)
    (σ : StrategyProfile (S := S) (A := A)) (i : I) :
    G.expectedTotal (n + 1) h s σ i =
      (FinDist.productD (G.mixedAt σ h s)).expect fun a ↦
        G.payoff i s a +
          (G.transition s a).expect fun s' ↦
            G.expectedTotal n ((s, a) :: h) s' σ i := rfl

/-- The zero-horizon average is zero by convention. -/
@[simp] lemma expectedAverage_zero (s : S) (σ : StrategyProfile (S := S) (A := A)) (i : I) :
    G.expectedAverage 0 s σ i = 0 := by simp [expectedAverage]

omit [Fintype I] in
/-- Deviating to one's own strategy changes nothing. -/
lemma deviate_self (σ : StrategyProfile (S := S) (A := A)) (i : I) :
    G.deviate σ i (σ i) = σ :=
  Function.update_eq_self i σ

omit [Fintype I] [Fintype S] [DecidableEq I] in
/-- A stationary strategy prescribes the same mixture at every history. -/
@[simp] lemma stationary_mixedAt {i : I} (τ : StationaryStrategy (S := S) (A := A) i)
    (h : History (S := S) (A := A)) (s : S) :
    StationaryStrategy.toBehavioral τ h s = τ s := rfl

/-- A uniform stage-payoff bound bounds expected total payoff. -/
lemma expectedTotal_le_of_payoff_le {c : ℝ} (hc : ∀ i s a, G.payoff i s a ≤ c) :
    ∀ (n : ℕ) (h : History (S := S) (A := A)) (s : S)
      (σ : StrategyProfile (S := S) (A := A)) (i : I),
      G.expectedTotal n h s σ i ≤ n * c := by
  intro n
  induction n with
  | zero => intro h s σ i; simp
  | succ n ih =>
      intro h s σ i
      rw [G.expectedTotal_succ]
      refine le_trans (FinDist.expect_mono _ _ (fun _ ↦ c + n * c) fun a ↦ ?_) ?_
      · refine add_le_add (hc i s a) ?_
        refine le_trans (FinDist.expect_mono _ _ (fun _ ↦ (n : ℝ) * c)
          fun s' ↦ ih _ s' σ i) ?_
        rw [FinDist.expect_const]
      · rw [FinDist.expect_const]
        push_cast
        linarith

/-- Uniform equilibrium at a larger tolerance is weaker. -/
lemma isUniformEpsEquilibrium_mono {ε ε' : ℝ} (hε : ε ≤ ε')
    {N₀ : ℕ} {s : S} {σ : StrategyProfile (S := S) (A := A)} {v : I → ℝ}
    (h : G.IsUniformEpsEquilibrium ε N₀ s σ v) :
    G.IsUniformEpsEquilibrium ε' N₀ s σ v := by
  intro n hn
  obtain ⟨heq, htarget⟩ := h n hn
  constructor
  · intro i τ
    exact le_trans (heq i τ) (by linarith)
  · intro i
    exact le_trans (htarget i) hε

end StochasticGame

end MathEconLib.GameTheory
