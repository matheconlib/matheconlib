/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

import MathEconLib

/-!
# Public import for the information-expansion characterization

Pin the statewise induction identity, the expanded equilibrium and the characterization of
obedience through `import MathEconLib` alone.
-/

open MathEconLib.GameTheory MathEconLib.Probability MathEconLib.GameTheory.BayesCorrelated

namespace MathEconLibTest.GameTheory.BayesCorrelatedExpansion

universe u

variable {I Ω : Type*} {T : I → Type*} {A : I → Type u} {E : I → Type*}
  [Fintype I] [DecidableEq I] [Fintype Ω] [∀ i, Fintype (T i)] [∀ i, Fintype (A i)]
  [∀ i, Fintype (E i)]
  (G : Ω → StrategicGame I A ℝ) (ψ : FinDist Ω) (π : Ω → FinDist (∀ i, T i))
  (σ : Ω → (∀ i, T i) → FinDist (∀ i, A i)) (q : Expansion π E)
  (β : ∀ i, T i → E i → FinDist (A i))

example (ω : Ω) (t : ∀ i, T i) : ∑ e, q.law ω (t, e) = π ω t := q.sum_law_eq ω t

example : Induces π σ q β ↔
    ∀ ω t a, π ω t * σ ω t a = ∑ e, q.law ω (t, e) * ∏ i, β i (t i) (e i) (a i) := Iff.rfl

open Classical in
example (i : I) (s : T i) (ε : E i) (c : A i) :
    expandedInterimPayoff G ψ q β i s ε c =
      ∑ ω, ∑ t, ∑ e, ∑ a, if t i = s ∧ e i = ε then
        ψ ω * q.law ω (t, e) * (∏ j, β j (t j) (e j) (a j)) *
          (G ω).payoff i (Function.update a i c)
      else 0 := by
  unfold expandedInterimPayoff
  congr

example : IsExpandedBNE G ψ q β ↔ ∀ i s ε r b, 0 < β i s ε r →
    expandedInterimPayoff G ψ q β i s ε b ≤ expandedInterimPayoff G ψ q β i s ε r := Iff.rfl

example (hind : Induces π σ q β) (i : I) (s : T i) (r b : A i) :
    obedienceSlack G ψ π σ i s r b = ∑ ε, β i s ε r *
      (expandedInterimPayoff G ψ q β i s ε r - expandedInterimPayoff G ψ q β i s ε b) :=
  obedienceSlack_eq_sum_mul_sub G ψ q β hind i s r b

example (hβ : IsExpandedBNE G ψ q β) (hind : Induces π σ q β) : IsObedient G ψ π σ :=
  isObedient_of_isExpandedBNE_of_induces G ψ q β hβ hind

example (ω : Ω) (t : ∀ i, T i) (e : ∀ i, A i) :
    (recommendationExpansion π σ).law ω (t, e) = π ω t * σ ω t e :=
  recommendationExpansion_law_apply π σ ω t e

example [∀ i, DecidableEq (A i)] (i : I) (s : T i) (r : A i) :
    followRecommendation i s r = FinDist.pure r := rfl

example [∀ i, DecidableEq (A i)] :
    Induces π σ (recommendationExpansion π σ) followRecommendation :=
  induces_recommendationExpansion_followRecommendation π σ

example [∀ i, DecidableEq (A i)] :
    IsExpandedBNE G ψ (recommendationExpansion π σ) followRecommendation ↔
      IsObedient G ψ π σ :=
  isExpandedBNE_followRecommendation_iff G ψ π σ

example : IsObedient G ψ π σ ↔ ∃ (E : I → Type u) (_ : ∀ i, Fintype (E i))
    (q : Expansion π E) (β : ∀ i, T i → E i → FinDist (A i)),
    IsExpandedBNE G ψ q β ∧ Induces π σ q β :=
  isObedient_iff_exists_isExpandedBNE_induces G ψ π σ

end MathEconLibTest.GameTheory.BayesCorrelatedExpansion
