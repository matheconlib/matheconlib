/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-! Public signatures for the stochastic discount interval and horizon bound. -/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming.StochasticBellman NNReal

variable {S A : Type*} [Fintype S] (M : Model S A) (β : ℝ≥0)

example [DecidableEq S] (D : MathEconLib.DynamicProgramming.FiniteDecisionProblem S A)
    (v : S → ℝ) : bellman (ofDeterministic D) β v = D.bellman β v :=
  bellman_ofDeterministic β D v

example [DecidableEq S] (D : MathEconLib.DynamicProgramming.FiniteDecisionProblem S A)
    (hβ : β < 1) : valueFunction (ofDeterministic D) β hβ = D.valueFunction β hβ :=
  valueFunction_ofDeterministic β D hβ

example (o : S) {k l : ℝ}
    (hk : 0 ≤ k) (hk1 : k < 1) (mix : RowBound M k) (hl : l < 1)
    (v : S → ℝ) (s : S) (a b : A) (m : ℝ)
    (lo : MarginTest M v k l s a b m) (hi : MarginTest M v k 1 s a b m) :
    (∀ t : ℝ≥0, l ≤ (t : ℝ) → ∀ ht : t < 1, m ≤ gap M t (valueFunction M t ht) s a b) ∧
    (∃ w : S → ℝ, ∃ g : ℝ, (∀ i, bellman M 1 w i = w i + g) ∧ m ≤ gap M 1 w s a b) :=
  interval_certificate M o hk hk1 mix hl v s a b m lo hi

example (o : S) {k l R : ℝ}
    (hk : 0 ≤ k) (hk1 : k < 1) (mix : RowBound M k) (hl : l < 1)
    (hr : ∀ i j, bellman M 0 0 i - bellman M 0 0 j ≤ R)
    (v : S → ℝ) (π : S → A) (ha : ∀ s, π s ∈ M.menu s)
    (lo : ∀ s b, b ∈ M.menu s → MarginTest M v k l s (π s) b 0)
    (hi : ∀ s b, b ∈ M.menu s → MarginTest M v k 1 s (π s) b 0)
    (hlβ : l ≤ (β : ℝ)) (hb : β ≤ 1) :
    ∃ w : S → ℝ, ∃ g : ℝ, (β < 1 → g = 0) ∧ (∀ s, bellman M β w s = w s + g) ∧
      (∀ s, policyStep M β π w s = w s + g) ∧
      ∀ n : ℕ, ∀ s, (bellman M β)^[n] 0 s - (policyStep M β π)^[n] 0 s ≤
        (β : ℝ) ^ n * (R / (1 - (β : ℝ) * k)) :=
  uniform_policy M β o hk hk1 mix hl hr v π ha lo hi hlβ hb

example {k : ℝ} {l u : ℝ≥0}
    (hk : 0 ≤ k) (mix : RowBound M k) (hlu : l < u) (hu : u < 1)
    (hku : (u : ℝ) * k < 1) (v : S → ℝ) (s : S) (a b : A) (m : ℝ)
    (lo : MarginTest M v k l s a b m) (hi : MarginTest M v k u s a b m)
    (hlβ : l ≤ β) (hβu : β ≤ u) :
    m ≤ gap M β (valueFunction M β (hβu.trans_lt hu)) s a b :=
  discounted_interval_certificate M β hk mix hlu hu hku v s a b m lo hi hlβ hβu

example {k : ℝ} {l u : ℝ≥0}
    (hk : 0 ≤ k) (mix : RowBound M k) (hlu : l < u) (hu : u < 1)
    (hku : (u : ℝ) * k < 1) (v : S → ℝ) (π : S → A) (ha : ∀ s, π s ∈ M.menu s)
    (lo : ∀ s b, b ∈ M.menu s → MarginTest M v k l s (π s) b 0)
    (hi : ∀ s b, b ∈ M.menu s → MarginTest M v k u s (π s) b 0)
    (hlβ : l ≤ β) (hβu : β ≤ u) :
    policyStep M β π (valueFunction M β (hβu.trans_lt hu)) =
      valueFunction M β (hβu.trans_lt hu) :=
  discounted_interval_policy M β hk mix hlu hu hku v π ha lo hi hlβ hβu
