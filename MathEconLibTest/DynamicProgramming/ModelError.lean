/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-! Public signatures for joint reward and transition errors. -/

open MathEconLib.Probability MathEconLib.DynamicProgramming.StochasticBellman NNReal

namespace MathEconLibTest.DynamicProgramming.ModelError

variable {S A : Type*} [Fintype S] (M N : Model S A) (β : ℝ≥0) (hβ : β < 1)

example (p q : FinDist S) (f g : S → ℝ) {D C : ℝ}
    (hd : ∀ i, f i - g i ≤ D) (hc : ∀ i j, f i - g j ≤ C) :
    p.expect f - q.expect g ≤ D + tv p q * (C - D) :=
  expect_sub_le_overlap p q f g hd hc

example {R B : ℝ}
    (hm : ∀ s, M.menu s ⊆ N.menu s)
    (hr : ∀ s, ∀ a ∈ M.menu s, ∀ t, ∀ b ∈ N.menu t, M.reward s a - N.reward t b ≤ R)
    (hc : ∀ s, ∀ a ∈ M.menu s, M.reward s a - N.reward s a +
      (β : ℝ) * tv (M.row s a) (N.row s a) * (R / (1 - (β : ℝ)) - B) ≤
        (1 - (β : ℝ)) * B) (s : S) :
    valueFunction M β hβ s - valueFunction N β hβ s ≤ B :=
  value_sub_le_of_model_budget M N β hβ hm hr hc s

example {R ε δ : ℝ} (he : ε ≤ R) (hd : 0 ≤ δ)
    (hm : ∀ s, M.menu s ⊆ N.menu s)
    (hr : ∀ s, ∀ a ∈ M.menu s, ∀ t, ∀ b ∈ N.menu t, M.reward s a - N.reward t b ≤ R)
    (hf : ∀ s, ∀ a ∈ M.menu s, M.reward s a - N.reward s a ≤ ε)
    (ht : ∀ s, ∀ a ∈ M.menu s, tv (M.row s a) (N.row s a) ≤ δ) (s : S) :
    valueFunction M β hβ s - valueFunction N β hβ s ≤
      (ε + (β : ℝ) * δ * (R / (1 - (β : ℝ)))) / (1 - (β : ℝ) + (β : ℝ) * δ) :=
  value_sub_le_of_model_error M N β hβ he hd hm hr hf ht s

example {R ε δ : ℝ} (he : ε ≤ R) (hd : 0 ≤ δ)
    (hm : M.menu = N.menu)
    (hr : ∀ s, ∀ a ∈ M.menu s, ∀ t, ∀ b ∈ N.menu t, |M.reward s a - N.reward t b| ≤ R)
    (hf : ∀ s, ∀ a ∈ M.menu s, |M.reward s a - N.reward s a| ≤ ε)
    (ht : ∀ s, ∀ a ∈ M.menu s, tv (M.row s a) (N.row s a) ≤ δ)
    (π : S → A) (ha : ∀ s, π s ∈ M.menu s) (x y : S → ℝ)
    (hx : policyStep M β π x = x) (hy : policyStep N β π y = y) (s : S) :
    valueFunction M β hβ s - x s ≤ valueFunction N β hβ s - y s +
      2 * ((ε + (β : ℝ) * δ * (R / (1 - (β : ℝ)))) / (1 - (β : ℝ) + (β : ℝ) * δ)) :=
  policy_loss_le_of_model_error M N β hβ he hd hm hr hf ht π ha x y hx hy s

end MathEconLibTest.DynamicProgramming.ModelError
