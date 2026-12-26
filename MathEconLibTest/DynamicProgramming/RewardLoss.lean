/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-! Public signatures for discounted reward misspecification. -/

open MathEconLib.DynamicProgramming.StochasticBellman NNReal

namespace MathEconLibTest.DynamicProgramming.RewardLoss

variable {S A : Type*} [Fintype S] (M : Model S A) (β : ℝ≥0) (hβ : β < 1)

example (r : S → A → ℝ) (π : S → A) (v w L U : S → ℝ)
    (ha : ∀ s, π s ∈ M.menu s)
    (hv : policyStep { M with reward := r } β π v = v)
    (hw : policyStep { M with reward := r + M.reward } β π w = w)
    (hl : ∀ s, ∀ a ∈ M.menu s, L s ≤ score M β L s a)
    (hu : ∀ s, ∀ a ∈ M.menu s, score M β U s a ≤ U s) (s : S) :
    valueFunction { M with reward := r + M.reward } β hβ s - w s ≤
      valueFunction { M with reward := r } β hβ s - v s + (U s - L s) :=
  policy_loss_le_of_reward_bounds M β hβ r π v w L U ha hv hw hl hu s

example (m : ℝ) (hm : 0 ≤ m) :
    ∃ (r : S → A → ℝ) (π : S → A) (w : S → ℝ),
      (∀ s, π s ∈ M.menu s) ∧
      policyStep { M with reward := r } β π (valueFunction { M with reward := r } β hβ) =
        valueFunction { M with reward := r } β hβ ∧
      (∀ s, ∀ a ∈ M.menu s, a ≠ π s →
        gap { M with reward := r } β (valueFunction { M with reward := r } β hβ) s (π s) a = m) ∧
      policyStep { M with reward := r + M.reward } β π w = w ∧
      ∀ s, valueFunction M β hβ s + valueFunction { M with reward := -M.reward } β hβ s -
        m / (1 - (β : ℝ)) ≤ valueFunction { M with reward := r + M.reward } β hβ s - w s :=
  reward_loss_with_margin M β hβ m hm

example :
    IsGreatest {loss : S → ℝ | ∃ (r : S → A → ℝ) (π : S → A) (w : S → ℝ),
      (∀ s, π s ∈ M.menu s) ∧
      policyStep { M with reward := r } β π (valueFunction { M with reward := r } β hβ) =
        valueFunction { M with reward := r } β hβ ∧
      policyStep { M with reward := r + M.reward } β π w = w ∧
      loss = valueFunction { M with reward := r + M.reward } β hβ - w}
      (valueFunction M β hβ + valueFunction { M with reward := -M.reward } β hβ) :=
  worst_reward_loss M β hβ

example :
    IsLeast {b : S → ℝ | ∃ L U : S → ℝ,
      (∀ s, ∀ a ∈ M.menu s, L s ≤ score M β L s a) ∧
      (∀ s, ∀ a ∈ M.menu s, score M β U s a ≤ U s) ∧ b = U - L}
      (valueFunction M β hβ + valueFunction { M with reward := -M.reward } β hβ) :=
  least_reward_width M β hβ

example (p : S → ℝ) (l u : ℝ)
    (hl : ∀ s, ∀ a ∈ M.menu s, l ≤ score M β p s a - p s)
    (hu : ∀ s, ∀ a ∈ M.menu s, score M β p s a - p s ≤ u) (s : S) :
    valueFunction M β hβ s + valueFunction { M with reward := -M.reward } β hβ s ≤
      (u - l) / (1 - (β : ℝ)) :=
  reward_loss_le_of_interval M β hβ p l u hl hu s

example :
    valueFunction M β hβ + valueFunction { M with reward := -M.reward } β hβ = 0 ↔
      ∃ p : S → ℝ, ∀ s, ∀ a ∈ M.menu s,
        M.reward s a = p s - (β : ℝ) * (M.row s a).expect p :=
  reward_loss_eq_zero_iff M β hβ

end MathEconLibTest.DynamicProgramming.RewardLoss
