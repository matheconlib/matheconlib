/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
  Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import MathEconLib.GameTheory.Strategic.Basic
public import MathEconLib.ForMathlib.Order.SaddlePoint
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.SaddlePoint

/-!
# Zero-sum games: Nash equilibria are saddle points

In a two-player game where player 1's payoff is the negation of player 0's, player 0 maximizes
and player 1 minimizes the same function. A profile is then a Nash equilibrium exactly when it is
a saddle point of player 0's payoff: no unilateral deviation by player 0 raises it and no
unilateral deviation by player 1 lowers it. The profile supplies the incumbent actions, so the
equivalence needs no finiteness, topology, or nonemptiness assumptions, and the two players may
have different action types.

Any two saddle points give player 0 the same payoff. This needs only a partial order on payoffs,
not the zero-sum assumption, and it applies to the mixed extensions as well. In a zero-sum game,
all Nash equilibria therefore give player 0 the same payoff.

## Main statements

* `StrategicGame.isNash_iff_saddle_of_zeroSum`: In a zero-sum two-player game, Nash equilibrium
  is equivalent to the two saddle inequalities for player 0's payoff.
* `StrategicGame.isNash_iff_isSaddlePointOn_of_zeroSum`: The same statement in terms of
  Mathlib's `IsSaddlePointOn`, with the minimizing action first.
* `StrategicGame.isSaddlePointOn_payoff_zero_iff`: The saddle inequalities for player 0's payoff
  are Mathlib's `IsSaddlePointOn`, for any preordered payoff type.
* `StrategicGame.payoff_zero_eq_of_saddle`: Two profiles satisfying the saddle inequalities give
  player 0 the same payoff.
* `StrategicGame.payoff_zero_eq_of_isNash_of_zeroSum`: In a zero-sum two-player game, all Nash
  equilibria give player 0 the same payoff.

## Tags

zero-sum game, saddle point, nash equilibrium
-/

@[expose] public section

namespace MathEconLib.GameTheory.StrategicGame

variable {A : Fin 2 → Type*} {V : Type*}

/-- In a two-player game where player 1's payoff is the negation of player 0's, a profile is Nash
exactly when player 0 cannot raise and player 1 cannot lower player 0's payoff by a unilateral
deviation. -/
theorem isNash_iff_saddle_of_zeroSum [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V]
    (G : StrategicGame (Fin 2) A V) (hG : G.payoff 1 = -G.payoff 0) (s : ∀ i, A i) :
    G.IsNash s ↔
      (∀ a₀ : A 0, G.payoff 0 (Function.update s 0 a₀) ≤ G.payoff 0 s) ∧
      ∀ a₁ : A 1, G.payoff 0 s ≤ G.payoff 0 (Function.update s 1 a₁) := by
  simp only [isNash_iff, Fin.forall_fin_two, hG, Pi.neg_apply, neg_le_neg_iff]

/-- Replacing the second coordinate of a two-player profile is the same as rebuilding the profile
from player 0's incumbent action and the new action of player 1. -/
private lemma piFinTwoEquiv_symm_mk_zero (s : ∀ i, A i) (a₁ : A 1) :
    (piFinTwoEquiv A).symm (s 0, a₁) = Function.update s 1 a₁ := by
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;> simp [piFinTwoEquiv]

/-- Replacing the first coordinate of a two-player profile is the same as rebuilding the profile
from the new action of player 0 and player 1's incumbent action. -/
private lemma piFinTwoEquiv_symm_mk_one (s : ∀ i, A i) (a₀ : A 0) :
    (piFinTwoEquiv A).symm (a₀, s 1) = Function.update s 0 a₀ := by
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;> simp [piFinTwoEquiv]

/-- Rebuilding a two-player profile from its own two actions gives the profile back. -/
private lemma piFinTwoEquiv_symm_mk_self (s : ∀ i, A i) :
    (piFinTwoEquiv A).symm (s 0, s 1) = s :=
  (piFinTwoEquiv A).symm_apply_apply s

/-- The saddle inequalities for player 0's payoff at a two-player profile say exactly that its
actions form a saddle point of player 0's payoff, viewed as a function of player 1's minimizing
action and then player 0's maximizing action. -/
theorem isSaddlePointOn_payoff_zero_iff [Preorder V] (G : StrategicGame (Fin 2) A V)
    (s : ∀ i, A i) :
    IsSaddlePointOn Set.univ Set.univ
        (fun (a₁ : A 1) (a₀ : A 0) ↦ G.payoff 0 ((piFinTwoEquiv A).symm (a₀, a₁))) (s 1) (s 0) ↔
      (∀ a₀ : A 0, G.payoff 0 (Function.update s 0 a₀) ≤ G.payoff 0 s) ∧
      ∀ a₁ : A 1, G.payoff 0 s ≤ G.payoff 0 (Function.update s 1 a₁) := by
  simp only [IsSaddlePointOn, Set.mem_univ, forall_const, piFinTwoEquiv_symm_mk_zero,
    piFinTwoEquiv_symm_mk_one]
  constructor
  · intro h
    refine ⟨fun a₀ ↦ ?_, fun a₁ ↦ ?_⟩
    · simpa using h (s 1) a₀
    · simpa using h a₁ (s 0)
  · rintro ⟨h₀, h₁⟩ a₁ a₀
    exact (h₀ a₀).trans (h₁ a₁)

/-- In a two-player zero-sum game, a profile is Nash exactly when its actions form a saddle point
of player 0's payoff, viewed as a function of player 1's minimizing action and then player 0's
maximizing action. -/
theorem isNash_iff_isSaddlePointOn_of_zeroSum [AddCommGroup V] [PartialOrder V]
    [IsOrderedAddMonoid V] (G : StrategicGame (Fin 2) A V) (hG : G.payoff 1 = -G.payoff 0)
    (s : ∀ i, A i) :
    G.IsNash s ↔ IsSaddlePointOn Set.univ Set.univ
      (fun (a₁ : A 1) (a₀ : A 0) ↦ G.payoff 0 ((piFinTwoEquiv A).symm (a₀, a₁)))
      (s 1) (s 0) := by
  rw [G.isNash_iff_saddle_of_zeroSum hG, G.isSaddlePointOn_payoff_zero_iff]

/-- Two profiles that satisfy the saddle inequalities for player 0's payoff give player 0 the same
payoff. The proof is `IsSaddlePointOn.value_eq` applied to the two saddle points; it uses neither
the zero-sum assumption nor any algebraic structure on payoffs. -/
theorem payoff_zero_eq_of_saddle [PartialOrder V] (G : StrategicGame (Fin 2) A V)
    {s t : ∀ i, A i}
    (hs₀ : ∀ a₀ : A 0, G.payoff 0 (Function.update s 0 a₀) ≤ G.payoff 0 s)
    (hs₁ : ∀ a₁ : A 1, G.payoff 0 s ≤ G.payoff 0 (Function.update s 1 a₁))
    (ht₀ : ∀ a₀ : A 0, G.payoff 0 (Function.update t 0 a₀) ≤ G.payoff 0 t)
    (ht₁ : ∀ a₁ : A 1, G.payoff 0 t ≤ G.payoff 0 (Function.update t 1 a₁)) :
    G.payoff 0 s = G.payoff 0 t := by
  have h := ((G.isSaddlePointOn_payoff_zero_iff s).2 ⟨hs₀, hs₁⟩).value_eq (Set.mem_univ _)
    (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
    ((G.isSaddlePointOn_payoff_zero_iff t).2 ⟨ht₀, ht₁⟩)
  rwa [piFinTwoEquiv_symm_mk_self, piFinTwoEquiv_symm_mk_self] at h

/-- In a two-player zero-sum game, all Nash equilibria give player 0 the same payoff. -/
theorem payoff_zero_eq_of_isNash_of_zeroSum [AddCommGroup V] [PartialOrder V]
    [IsOrderedAddMonoid V] (G : StrategicGame (Fin 2) A V) (hG : G.payoff 1 = -G.payoff 0)
    {s t : ∀ i, A i} (hs : G.IsNash s) (ht : G.IsNash t) :
    G.payoff 0 s = G.payoff 0 t :=
  have hs' := (G.isNash_iff_saddle_of_zeroSum hG s).1 hs
  have ht' := (G.isNash_iff_saddle_of_zeroSum hG t).1 ht
  G.payoff_zero_eq_of_saddle hs'.1 hs'.2 ht'.1 ht'.2

end MathEconLib.GameTheory.StrategicGame
