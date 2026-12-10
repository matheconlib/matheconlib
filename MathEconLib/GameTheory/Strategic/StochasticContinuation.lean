/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.GameTheory.Strategic.Mixed.Finite

/-!
# Continuation payoffs under independent finite mixed profiles

A statewise action-conditioned transition row and a stationary independent mixed profile
induce a finite distribution over successor states. Its continuation expectation agrees
with the action-conditioned continuation expectation. Discounted immediate and continuation
payoffs can therefore be evaluated separately without introducing a new game carrier.

This is the first algebraic slice of #491. It asserts neither a Shapley fixed point nor
an equilibrium or history-dependent verification theorem.

## References

Lloyd S. Shapley (1953), *Stochastic Games*, Proceedings of the National Academy of Sciences
39(10), 1095–1100. https://doi.org/10.1073/pnas.39.10.1095

## Tags

finite stochastic games, mixed profiles, continuation payoffs
-/

@[expose] public noncomputable section

open MathEconLib.Probability

namespace MathEconLib.GameTheory.StrategicGame

variable {S : Type*} [Fintype S]
variable {A : S → Fin 2 → Type*}
variable [∀ s i, Fintype (A s i)] [∀ s i, DecidableEq (A s i)]

/-- The transition row induced by the independent mixed profile at a state. -/
def mixedTransitionRow (P : ∀ s, (∀ i, A s i) → FinDist S)
    (σ : ∀ s, FiniteMixedStrategy (A s)) (s : S) : FinDist S :=
  FinDist.finMixture (FinDist.productD (σ s)) (P s)

/-- Evaluating continuation under the induced transition row is iterated finite expectation. -/
theorem expect_mixedTransitionRow (P : ∀ s, (∀ i, A s i) → FinDist S)
    (σ : ∀ s, FiniteMixedStrategy (A s)) (s : S) (v : S → ℝ) :
    (mixedTransitionRow P σ s).expect v =
      (FinDist.productD (σ s)).expect (fun a ↦ (P s a).expect v) :=
  FinDist.expect_finMixture _ _ _

/-- Discounting and adding the immediate payoff commute with averaging over the
independent mixed profile. The identity is algebraic and needs no restriction on discount. -/
theorem expect_discountedContinuation (P : ∀ s, (∀ i, A s i) → FinDist S)
    (σ : ∀ s, FiniteMixedStrategy (A s)) (r : ∀ s, (∀ i, A s i) → ℝ)
    (s : S) (β : ℝ) (v : S → ℝ) :
    (FinDist.productD (σ s)).expect (fun a ↦ r s a + β * (P s a).expect v) =
      (FinDist.productD (σ s)).expect (r s) + β * (mixedTransitionRow P σ s).expect v := by
  rw [expect_mixedTransitionRow]
  let μ := FinDist.productD (σ s)
  let f : (∀ i, A s i) → ℝ := fun a ↦ (P s a).expect v
  change μ.expect (r s + β • f) = μ.expect (r s) + β • μ.expect f
  rw [FinDist.expect_add, FinDist.expect_smul]

/-- A strategic game's finite expected payoff agrees with the induced-row formula
when its stage payoff is immediate reward plus discounted continuation.
This is an adapter to the existing strategic-game API, not a new game carrier. -/
theorem finiteExpectedPayoff_eq_discountedContinuation (P : ∀ s, (∀ i, A s i) → FinDist S)
    (σ : ∀ s, FiniteMixedStrategy (A s)) (r : ∀ s, (∀ i, A s i) → ℝ)
    (s : S) (β : ℝ) (v : S → ℝ) (G : StrategicGame (Fin 2) (A s) ℝ) (i : Fin 2)
    (hpay : G.payoff i = fun a ↦ r s a + β * (P s a).expect v) :
    G.finiteExpectedPayoff i (σ s) =
      (FinDist.productD (σ s)).expect (r s) + β * (mixedTransitionRow P σ s).expect v := by
  unfold finiteExpectedPayoff
  rw [hpay]
  exact expect_discountedContinuation P σ r s β v

end MathEconLib.GameTheory.StrategicGame
