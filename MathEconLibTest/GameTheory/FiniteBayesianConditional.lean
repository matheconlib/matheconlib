/-
Copyright (c) 2026 Jingyuan Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingyuan Li
-/
module

import MathEconLib

/-!
# Finite interim payoffs as conditional expectations: API pins

This client imports only the public `MathEconLib` umbrella. It pins the exact statements of the
conditional-expectation bridges for finite Bayesian games, with independent universes for players,
types, actions, and payoffs, together with the event-congruence lemma for conditional expectations
and the unchanged statement of `exAntePayoffFin_update`.

Fixture checks for the positive fiber, the null fiber, and a prescribed-versus-deviating comparison
are in `MathEconLibTest/GameTheory/FiniteBayesian.lean`.
-/

open Function MathEconLib.GameTheory MathEconLib.Probability

universe uI uT uA uV uW uX

namespace MathEconLibTest.FiniteBayesianConditional

variable {I : Type uI} {Θ : I → Type uT} {A : I → Type uA}
  [Fintype I] [DecidableEq I] [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)]
  (d : FinDist (∀ i, Θ i))

/-! ## Event congruence -/

example {α : Type uX} [Fintype α] {V : Type uV} [AddCommMonoid V] [Module ℝ V] (p : FinDist α)
    (e : Set α) [DecidablePred (· ∈ e)] (hpos : 0 < p.probEvent e) {f g : α → V}
    (hfg : ∀ x ∈ e, f x = g x) :
    (p.conditionalOn e hpos).expect f = (p.conditionalOn e hpos).expect g :=
  FinDist.expect_conditionalOn_congr p e hpos hfg

/-! ## Interim payoff bridges, for module-valued payoffs -/

section Monoid

variable {V : Type uV} [AddCommMonoid V] [Module ℝ V] (G : BayesianGame I Θ A V)

example (i : I) (θ_i : Θ i) (a_i : A i) (s : G.PureStrategy) (hpos : 0 < d.marginalD i θ_i) :
    G.interimPayoffActionFin d i θ_i a_i s =
      (d.conditionalOn {θ | θ i = θ_i} (by rwa [FinDist.probEvent_coordFiber])).expect
        (fun θ => G.payoff i (update (G.actionProfile s θ) i a_i) θ) :=
  G.interimPayoffActionFin_eq_expect_conditionalOn d i θ_i a_i s hpos

example (i : I) (θ_i : Θ i) (s : G.PureStrategy) (hpos : 0 < d.marginalD i θ_i) :
    G.interimPayoffFin d i θ_i s =
      (d.conditionalOn {θ | θ i = θ_i} (by rwa [FinDist.probEvent_coordFiber])).expect
        (fun θ => G.payoff i (G.actionProfile s θ) θ) :=
  G.interimPayoffFin_eq_expect_conditionalOn d i θ_i s hpos

/-- The aggregation lemma keeps its statement, including at `[AddCommMonoid V]`. -/
example (i : I) (s : G.PureStrategy) (f : Θ i → A i) :
    G.exAntePayoffFin d i (update s i f) =
      ∑ t, d.marginalD i t • G.interimPayoffActionFin d i t (f t) s :=
  G.exAntePayoffFin_update d i s f

end Monoid

/-! ## Deviation gain, for payoffs in a real module that is an additive group -/

example {W : Type uW} [AddCommGroup W] [Module ℝ W] (H : BayesianGame I Θ A W) (i : I)
    (θ_i : Θ i) (a_i : A i) (s : H.PureStrategy) (hpos : 0 < d.marginalD i θ_i) :
    H.interimPayoffActionFin d i θ_i a_i s - H.interimPayoffFin d i θ_i s =
      (d.conditionalOn {θ | θ i = θ_i} (by rwa [FinDist.probEvent_coordFiber])).expect
        (fun θ => H.payoff i (update (H.actionProfile s θ) i a_i) θ -
          H.payoff i (H.actionProfile s θ) θ) :=
  BayesianGame.interimPayoffActionFin_sub_eq_expect_conditionalOn d H i θ_i a_i s hpos

end MathEconLibTest.FiniteBayesianConditional
