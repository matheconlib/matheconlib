/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.DynamicChoice.ChoiceRule
public import MathEconLibExamples.Econometrics.DynamicChoice.Information

/-!
# Finite random utility as a choice rule

The consumer observes a finite shock before choosing from the feasible menu.
Mixing the maximizing choices under the shock law gives probabilities compatible
with the expected maximum. Each shock uses the fixed tie choice of `menuMaxRule`.
The shock law and additive shocks are held fixed when comparing score vectors.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.DynamicChoice

variable {A E : Type*} [Fintype A] [Fintype E]

/-- Finite random utility with a fixed maximizing choice for every shock. -/
def expectedMaxRule (m : Finset A) (hm : m.Nonempty) (p : FinDist E)
    (shock : E → A → ℝ) : ChoiceRule A where
  surplus := expectedMax m hm p shock
  law u := FinDist.finMixture p
    (fun e => (menuMaxRule m hm).law (fun a => u a + shock e a))
  supports u v := by
    change p.expect (fun e => (menuMax m hm).eval (fun a => u a + shock e a)) +
      (FinDist.finMixture p
        (fun e => (menuMaxRule m hm).law (fun a => u a + shock e a))).expect
        (fun a => v a - u a) ≤
      p.expect (fun e => (menuMax m hm).eval (fun a => v a + shock e a))
    rw [FinDist.expect_finMixture, ← p.expect_add]
    apply p.expect_mono
    intro e
    simpa only [Pi.add_apply, add_sub_add_right_eq_sub, menuMaxRule] using
      (menuMaxRule m hm).supports (fun a => u a + shock e a) (fun a => v a + shock e a)

/-- Zero shocks recover the same deterministic maximizing choice, including ties. -/
theorem expectedMaxRule_zero_law (m : Finset A) (hm : m.Nonempty)
    (p : FinDist E) (u : A → ℝ) :
    (expectedMaxRule m hm p (fun _ _ => 0)).law u = (menuMaxRule m hm).law u := by
  simp only [expectedMaxRule, add_zero, FinDist.finMixture_const]

end MathEconLib.Examples.Econometrics.DynamicChoice
