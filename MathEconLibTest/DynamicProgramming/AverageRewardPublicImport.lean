/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Public average-reward interface

Import only the library umbrella, so a missing public export cannot be supplied by an internal
module or by a worked example. These checks pin every public declaration of
`MathEconLib.DynamicProgramming.AverageReward`: constant shifts and monotonicity of the score,
Bellman update and policy step; finite-horizon bounds and long-run averages; uniqueness of the
gain; uniqueness of the bias up to a constant under the row bound; and average optimality of a
greedy policy.
-/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming.StochasticBellman NNReal Filter
open scoped Topology

variable {S A : Type*} [Fintype S] (M : Model S A)

/-! ### Constant shifts and monotonicity -/

variable (β : ℝ≥0)

example (c : ℝ) (v : S → ℝ) (s : S) (a : A) :
    score M β (fun i => c + v i) s a = (β : ℝ) * c + score M β v s a :=
  score_const_add M β c v s a

example (c : ℝ) (v : S → ℝ) (s : S) :
    bellman M β (fun i => c + v i) s = (β : ℝ) * c + bellman M β v s :=
  bellman_const_add M β c v s

example {v w : S → ℝ} (h : ∀ i, v i ≤ w i) (s : S) (a : A) :
    score M β v s a ≤ score M β w s a :=
  score_mono M β h s a

example {v w : S → ℝ} (h : ∀ i, v i ≤ w i) (s : S) :
    bellman M β v s ≤ bellman M β w s :=
  bellman_mono M β h s

example (π : S → A) (c : ℝ) (v : S → ℝ) (s : S) :
    policyStep M β π (fun i => c + v i) s = (β : ℝ) * c + policyStep M β π v s :=
  policyStep_const_add M β π c v s

example (π : S → A) {v w : S → ℝ} (h : ∀ i, v i ≤ w i) (s : S) :
    policyStep M β π v s ≤ policyStep M β π w s :=
  policyStep_mono M β π h s

example (π : S → A) (hπ : ∀ s, π s ∈ M.menu s) (v : S → ℝ) (s : S) :
    policyStep M β π v s ≤ bellman M β v s :=
  policyStep_le_bellman M β π hπ v s

example (π : S → A) (hπ : ∀ s, π s ∈ M.menu s) (v : S → ℝ) (n : ℕ) (s : S) :
    (policyStep M β π)^[n] v s ≤ (bellman M β)^[n] v s :=
  iterate_policyStep_le_iterate_bellman M β π hπ v n s

/-! ### Growth at the gain rate -/

example (w : S → ℝ) (g : ℝ) (sol : ∀ i, bellman M 1 w i = w i + g)
    {l u : ℝ} (hl : ∀ i, l ≤ w i) (hu : ∀ i, w i ≤ u) (n : ℕ) (s : S) :
    w s - u + n * g ≤ (bellman M 1)^[n] 0 s ∧ (bellman M 1)^[n] 0 s ≤ w s - l + n * g :=
  iterate_bellman_bounds M w g sol hl hu n s

example (π : S → A) (w : S → ℝ) (g : ℝ)
    (opt : ∀ i, policyStep M 1 π w i = w i + g)
    {l u : ℝ} (hl : ∀ i, l ≤ w i) (hu : ∀ i, w i ≤ u) (n : ℕ) (s : S) :
    w s - u + n * g ≤ (policyStep M 1 π)^[n] 0 s ∧
      (policyStep M 1 π)^[n] 0 s ≤ w s - l + n * g :=
  iterate_policyStep_bounds M π w g opt hl hu n s

example (w : S → ℝ) (g : ℝ) (sol : ∀ i, bellman M 1 w i = w i + g) (s : S) :
    Tendsto (fun n : ℕ => (bellman M 1)^[n] 0 s / n) atTop (𝓝 g) :=
  tendsto_iterate_bellman_div M w g sol s

example (π : S → A) (w : S → ℝ) (g : ℝ)
    (opt : ∀ i, policyStep M 1 π w i = w i + g) (s : S) :
    Tendsto (fun n : ℕ => (policyStep M 1 π)^[n] 0 s / n) atTop (𝓝 g) :=
  tendsto_iterate_policyStep_div M π w g opt s

example (w : S → ℝ) (g : ℝ) (sol : ∀ i, bellman M 1 w i = w i + g) (π : S → A)
    (opt : ∀ i, policyStep M 1 π w i = w i + g)
    {l u : ℝ} (hl : ∀ i, l ≤ w i) (hu : ∀ i, w i ≤ u)
    (σ : S → A) (hσ : ∀ s, σ s ∈ M.menu s) (n : ℕ) (s : S) :
    (policyStep M 1 σ)^[n] 0 s ≤ (policyStep M 1 π)^[n] 0 s + (u - l) :=
  iterate_policyStep_le_of_greedy M w g sol π opt hl hu σ hσ n s

/-! ### Uniqueness -/

example [Nonempty S] {w v : S → ℝ} {g t : ℝ}
    (hw : ∀ i, bellman M 1 w i = w i + g) (hv : ∀ i, bellman M 1 v i = v i + t) :
    t = g :=
  gain_unique M hw hv

example [Nonempty S] {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1)
    (mix : RowBound M k) {w v : S → ℝ} {g t : ℝ}
    (hw : ∀ i, bellman M 1 w i = w i + g) (hv : ∀ i, bellman M 1 v i = v i + t) :
    t = g ∧ ∃ c : ℝ, ∀ i, v i = c + w i :=
  eq_const_add_of_solutions M hk hk1 mix hw hv

example (o : S) {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1) (mix : RowBound M k) :
    ∃! z : (S → ℝ) × ℝ, z.1 o = 0 ∧ ∀ i, bellman M 1 z.1 i = z.1 i + z.2 :=
  existsUnique_normalized_bias M o hk hk1 mix
