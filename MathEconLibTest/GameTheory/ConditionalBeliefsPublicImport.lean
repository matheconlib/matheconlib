/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

import MathEconLib.GameTheory.Strategic.Bayesian.Measurable.Beliefs

/-!
# Public conditional-belief transport

`MathEconLib.GameTheory.Strategic.Bayesian.Measurable.Beliefs` exposes the transport of
integrable profile functions into own-type/opponents coordinates. The pin restates it with only
the hypotheses it needs: no measurability of the function, no measurable structure on the
codomain and no probability assumption on the prior.
-/

open MeasureTheory MathEconLib.GameTheory.BayesianPrior

example {I : Type*} {Θ : I → Type*} [∀ i, MeasurableSpace (Θ i)] [DecidableEq I]
    {V : Type*} [NormedAddCommGroup V] {μ : Measure (∀ i, Θ i)} (B : ConditionalBeliefs μ)
    (i : I) {F : (∀ j, Θ j) → V} (hint : Integrable F μ) :
    Integrable (fun p : Θ i × OpponentProfile Θ i => F (insert i p.1 p.2))
      ((marginalType μ i).compProd (B.opponents i)) :=
  B.integrable_insert_of_integrable i hint
