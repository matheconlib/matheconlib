/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib.Decision.BlackwellGarbling

/-!
# Blackwell garbling regressions

Positive controls: value dominance under garbling, the Bellman-continuation
corollary, and reflexivity/transitivity of the information order.  The
axiom checks at the end pin the dependency closure to the standard axioms.
-/

open MathEconLib.Decision

namespace MathEconLibTest.Decision.BlackwellGarbling

variable {Θ X Y Z A S : Type*} [Fintype Θ] [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype A] [Nonempty A] [Fintype S]

example (p : Θ → ℝ) {E : FiniteExperiment Θ X} {F : FiniteExperiment Θ Y}
    (u : Θ → A → ℝ) (h : IsGarbling E F) :
    experimentValue p F u ≤ experimentValue p E u :=
  experimentValue_le_of_isGarbling p u h

example (p : Θ → ℝ) {E : FiniteExperiment Θ X} {F : FiniteExperiment Θ Y}
    (β : ℝ) (r : Θ → A → ℝ) (trans : Θ → A → S → ℝ) (v : S → ℝ)
    (h : IsGarbling E F) :
    experimentValue p F (fun θ a ↦ r θ a + β * ∑ s, trans θ a s * v s) ≤
      experimentValue p E (fun θ a ↦ r θ a + β * ∑ s, trans θ a s * v s) :=
  bellmanValue_le_of_isGarbling p β r trans v h

example (E : FiniteExperiment Θ X) : IsGarbling E E :=
  IsGarbling.refl E

example {E : FiniteExperiment Θ X} {F : FiniteExperiment Θ Y}
    {G : FiniteExperiment Θ Z} (h₁ : IsGarbling E F) (h₂ : IsGarbling F G) :
    IsGarbling E G :=
  h₁.trans h₂

#print axioms experimentValue_le_of_isGarbling
#print axioms bellmanValue_le_of_isGarbling
#print axioms IsGarbling.trans

end MathEconLibTest.Decision.BlackwellGarbling
