/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Agriculture.Fertilizer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Ordering fertilizer before the quote is fixed

The same rates remain available at every quote. Only the price per increment changes.
Regret compares the booked rate with what the grower could have earned knowing the quote.
The example uses a synthetic revenue table, without assigning probabilities to prices.
-/

@[expose] public section

namespace MathEconLib.Examples.Fertilizer

open Preferences

/-- No alternative earns more than the booked rate plus the allowance at this quote. -/
def Covers (R : ℕ → ℝ) (S : Set ℕ) (k : ℕ) (ε p : ℝ) : Prop :=
  ∀ j ∈ S, net R p j ≤ net R p k + ε

/-- Each competitor is most threatening at one of the two endpoints. -/
theorem covers_interval_iff {R : ℕ → ℝ} {S : Set ℕ} {k : ℕ} {ε lo hi : ℝ} (h : lo ≤ hi) :
    (∀ p ∈ Set.Icc lo hi, Covers R S k ε p) ↔
      Covers R S k ε lo ∧ Covers R S k ε hi := by
  constructor
  · intro all
    exact ⟨all lo ⟨le_rfl, h⟩, all hi ⟨h, le_rfl⟩⟩
  · rintro ⟨low, high⟩ p ⟨hl, hu⟩ j hj
    unfold net
    rcases le_total (k : ℝ) (j : ℝ) with hkj | hjk
    · have ht := low j hj
      unfold net at ht
      linarith only [ht, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hkj)]
    · have ht := high j hj
      unfold net at ht
      linarith only [ht, mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hjk)]

/-- A known optimum at a quote suffices to test that quote. -/
theorem covers_iff_optimum {R : ℕ → ℝ} {S : Set ℕ} {a : ℕ} {p : ℝ}
    (ha : a ∈ Choice.maximizers (Preference.ofUtility (net R p)) S) (k : ℕ) (ε : ℝ) :
    Covers R S k ε p ↔ net R p a ≤ net R p k + ε := by
  rw [Choice.mem_maximizers_ofUtility, isMaxOn_iff] at ha
  exact ⟨fun hc => hc a ha.1, fun ht j hj => (ha.2 j hj).trans ht⟩

/-- Two profit comparisons certify every price, even with ties at either endpoint. -/
theorem two_quotes_iff {R : ℕ → ℝ} {S : Set ℕ} {a b : ℕ} {lo hi : ℝ} (h : lo ≤ hi)
    (ha : a ∈ Choice.maximizers (Preference.ofUtility (net R lo)) S)
    (hb : b ∈ Choice.maximizers (Preference.ofUtility (net R hi)) S) (k : ℕ) (ε : ℝ) :
    (∀ p ∈ Set.Icc lo hi, Covers R S k ε p) ↔
      net R lo a ≤ net R lo k + ε ∧ net R hi b ≤ net R hi k + ε := by
  rw [covers_interval_iff h, covers_iff_optimum ha, covers_iff_optimum hb]

private theorem endpoint_choices :
    3 ∈ Choice.maximizers (Preference.ofUtility (net revenue 3)) (Set.Icc 0 3) ∧
    0 ∈ Choice.maximizers (Preference.ofUtility (net revenue 14)) (Set.Icc 0 3) := by
  simp only [Choice.mem_maximizers_ofUtility, isMaxOn_iff]
  refine ⟨⟨⟨by decide, le_rfl⟩, ?_⟩, ⟨⟨le_rfl, by decide⟩, ?_⟩⟩
  all_goals
    intro j hj
    have hu := hj.2
    rcases show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega with h | h | h | h <;>
      rw [h] <;> norm_num [net, revenue]

/-- Exact regret thresholds by booked rate. The two extreme rates are optimal at
the endpoints, yet neither minimizes the worst loss. -/
theorem guarantee_iff {k : ℕ} (hk : k ∈ Set.Icc (0 : ℕ) 3) (ε : ℝ) :
    (∀ p ∈ Set.Icc (3 : ℝ) 14, Covers revenue (Set.Icc 0 3) k ε p) ↔
      (if k = 0 then 15 else if k = 1 then 6 else if k = 2 then 8 else 18 : ℝ) ≤ ε := by
  rw [two_quotes_iff (by norm_num) endpoint_choices.1 endpoint_choices.2]
  have hu := hk.2
  rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with h | h | h | h <;>
    rw [h] <;> norm_num [net, revenue] <;> try constructor
  all_goals
    intro hbound
    first | (constructor <;> linarith) | linarith

/-- Exactly one increment guarantees at most six dollars of regret. -/
theorem unique_six_dollar_plan {k : ℕ} (hk : k ∈ Set.Icc (0 : ℕ) 3) :
    (∀ p ∈ Set.Icc (3 : ℝ) 14, Covers revenue (Set.Icc 0 3) k 6 p) ↔ k = 1 := by
  rw [guarantee_iff hk]
  have hu := hk.2
  rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with h | h | h | h <;>
    rw [h] <;> norm_num

end MathEconLib.Examples.Fertilizer
