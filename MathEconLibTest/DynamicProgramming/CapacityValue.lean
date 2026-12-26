/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-! Public signatures for dynamic capacity valuation. -/

open MathEconLib.DynamicProgramming.StochasticBellman NNReal

namespace MathEconLibTest.DynamicProgramming.CapacityValue

variable {S A : Type*} [Fintype S] (M N : Model S A) (β : ℝ≥0) (hβ : β < 1)

example (cost : S → ℝ) :
    (∀ s, valueFunction N β hβ s - valueFunction M β hβ s ≤ cost s) ↔
    ∃ U : S → ℝ, (∀ s, U s ≤ cost s) ∧ ∀ i, ∀ a ∈ N.menu i,
      score N β (valueFunction M β hβ) i a - valueFunction M β hβ i +
        (β : ℝ) * (N.row i a).expect U ≤ U i :=
  value_gain_le_iff M N β hβ cost

variable {K : Type*} [Fintype K] (load : S → A → K → ℝ) (b b' : S → K → ℝ)

example (π : S → A) (p : S → K → ℝ) (U : S → ℝ)
    (ho : policyStep N β π (valueFunction N β hβ) = valueFunction N β hβ)
    (hf : ∀ i k, load i (π i) k ≤ b' i k) (hp : ∀ i k, 0 ≤ p i k)
    (hs : ∀ i, score N β (valueFunction M β hβ) i (π i) - valueFunction M β hβ i ≤
      ∑ k, p i k * (load i (π i) k - b i k))
    (hu : ∀ i, (∑ k, p i k * (b' i k - b i k)) +
      (β : ℝ) * (N.row i (π i)).expect U ≤ U i) (s : S) :
    valueFunction N β hβ s - valueFunction M β hβ s ≤ U s :=
  capacity_gain_le M N β hβ load b b' π p U ho hf hp hs hu s

example (π σ : S → A) (p q : S → K → ℝ) (L U : S → ℝ)
    (ho : policyStep M β π (valueFunction M β hβ) = valueFunction M β hβ)
    (hn : policyStep N β σ (valueFunction N β hβ) = valueFunction N β hβ)
    (hf : ∀ i k, load i (π i) k ≤ b i k) (hg : ∀ i k, load i (σ i) k ≤ b' i k)
    (hp : ∀ i k, 0 ≤ p i k) (hq : ∀ i k, 0 ≤ q i k)
    (hs : ∀ i, score N β (valueFunction M β hβ) i (σ i) - valueFunction M β hβ i ≤
      ∑ k, p i k * (load i (σ i) k - b i k))
    (ht : ∀ i, score M β (valueFunction N β hβ) i (π i) - valueFunction N β hβ i ≤
      ∑ k, q i k * (load i (π i) k - b' i k))
    (hl : ∀ i, L i ≤ (∑ k, q i k * (b' i k - b i k)) +
      (β : ℝ) * (M.row i (π i)).expect L)
    (hu : ∀ i, (∑ k, p i k * (b' i k - b i k)) +
      (β : ℝ) * (N.row i (σ i)).expect U ≤ U i) (s : S) :
    L s ≤ valueFunction N β hβ s - valueFunction M β hβ s ∧
    valueFunction N β hβ s - valueFunction M β hβ s ≤ U s :=
  capacity_gain_bounds M N β hβ load b b' π σ p q L U ho hn hf hg hp hq hs ht hl hu s

end MathEconLibTest.DynamicProgramming.CapacityValue
