/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-! Public signatures for inverse discounted action losses. -/

open MathEconLib.DynamicProgramming.StochasticBellman NNReal

namespace MathEconLibTest.DynamicProgramming.ActionLoss

variable {S A : Type*} [Fintype S] (M : Model S A) (β : ℝ≥0) (hβ : β < 1)

example (π : S → A) (ha : ∀ s, π s ∈ M.menu s) (D : S → A → Set ℝ) :
    (let V := valueFunction M β hβ
     policyStep M β π V = V ∧ ∀ s, ∀ a ∈ M.menu s, V s - score M β V s a ∈ D s a) ↔
    ∃ v : S → ℝ, policyStep M β π v = v ∧ ∀ s, ∀ a ∈ M.menu s,
      score M β v s a ≤ v s ∧ v s - score M β v s a ∈ D s a :=
  policy_loss_mem_iff M β hβ π ha D

example (d : S → A → ℝ) :
    (∀ s, ∀ a ∈ M.menu s,
      valueFunction M β hβ s - score M β (valueFunction M β hβ) s a = d s a) ↔
    (∀ s, ∀ a ∈ M.menu s, 0 ≤ d s a) ∧ (∀ s, ∃ a ∈ M.menu s, d s a = 0) ∧
    ∃ v : S → ℝ, ∀ s, ∀ a ∈ M.menu s,
      v s - (β : ℝ) * (M.row s a).expect v = M.reward s a + d s a :=
  action_loss_eq_iff M β hβ d

example (r : S → A → ℝ) :
    let N := { M with reward := r }
    (∀ s, ∀ a ∈ M.menu s,
      valueFunction N β hβ s - score N β (valueFunction N β hβ) s a =
      valueFunction M β hβ s - score M β (valueFunction M β hβ) s a) ↔
    ∃ p : S → ℝ, ∀ s, ∀ a ∈ M.menu s,
      r s a - M.reward s a = p s - (β : ℝ) * (M.row s a).expect p :=
  same_action_loss_iff M β hβ r

example {P T : Type*} [AddCommGroup P] [Module ℝ P]
    [AddCommGroup T] [Module ℝ T] (c : S → A → P →ₗ[ℝ] ℝ) (L : P →ₗ[ℝ] T) (p : P) :
    let net := fun q : P ↦ { M with reward := fun s a ↦ M.reward s a - c s a q }
    let V := fun q ↦ valueFunction (net q) β hβ
    let loss := fun q s a ↦ V q s - score (net q) β (V q) s a
    (∀ q, (∀ s, ∀ a ∈ M.menu s, loss q s a = loss p s a) → L q = L p) ↔
    ∀ (x : P) (u : S → ℝ), (∀ s, ∀ a ∈ M.menu s,
      c s a x = u s - (β : ℝ) * (M.row s a).expect u) → L x = 0 :=
  price_target_iff M β hβ c L p

end MathEconLibTest.DynamicProgramming.ActionLoss
