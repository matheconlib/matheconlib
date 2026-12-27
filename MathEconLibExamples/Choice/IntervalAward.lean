/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers

/-!
# Stopping a procurement comparison with partially observed bids

Surplus scores lie in independently attainable integer intervals. A higher priority wins a tie.
For each proposed award, one completion is worst against every rival simultaneously. Testing it
therefore certifies the same award across all completions. A common latent price can couple bids,
in which case that completion might be infeasible and the test is only sufficient.

The motivating bounded-score comparison is adapted from the
Frontier Lab margin experiment in the experiments/margin-certificate directory of
https://github.com/Svyable/frontier-lab.
Here the endpoints may be asymmetric, and the priority rule can certify equality.
-/

@[expose] public section

namespace MathEconLib.Examples.Choice.IntervalAward

open MathEconLib.Preferences MathEconLib.Choice

variable {A : Type*} (priority : A ↪ ℕ) (S : Set A) (a : A)

/-- The buyer awards the contract to a highest-surplus bid, with a fixed priority rule. -/
def wins (u : A → ℤ) : Prop :=
  a ∈ maximizers (CompletePreference.ofLinearOrder
    ((CompletePreference.ofUtility u).tieBreak priority)) S

/-- Only rivals tied for the winning score need a priority comparison. -/
theorem wins_iff (u : A → ℤ) :
    wins priority S a u ↔ a ∈ S ∧ ∀ b ∈ S,
      u b ≤ u a ∧ (u b = u a → priority b ≤ priority a) := by
  unfold wins
  rw [mem_maximizers_tieBreak_iff]
  change (a ∈ S ∧ ∀ b ∈ S, u b ≤ u a) ∧
    (∀ b, (b ∈ S ∧ ∀ c ∈ S, u c ≤ u b) → priority b ≤ priority a) ↔ _
  constructor
  · rintro ⟨⟨ha, best⟩, tie⟩
    exact ⟨ha, fun b hb => ⟨best b hb, fun e =>
      tie b ⟨hb, fun c hc => (best c hc).trans_eq e.symm⟩⟩⟩
  · rintro ⟨ha, h⟩
    exact ⟨⟨ha, fun b hb => (h b hb).1⟩, fun b hb =>
      (h b hb.1).2 (le_antisymm (h b hb.1).1 (hb.2 a ha))⟩

variable [DecidableEq A] (lo hi : A → ℤ)

/-- Set the candidate to its floor and all other bids to their ceilings. -/
def adverse (b : A) : ℤ := if b = a then lo b else hi b

/-- The adverse completion is a single necessary and sufficient test. -/
theorem all_wins_iff (ok : ∀ b ∈ S, lo b ≤ hi b) :
    (∀ u : A → ℤ, (∀ b ∈ S, lo b ≤ u b ∧ u b ≤ hi b) → wins priority S a u) ↔
      wins priority S a (adverse a lo hi) := by
  constructor
  · intro h
    refine h _ fun b hb => ?_
    have := ok b hb
    unfold adverse
    split <;> omega
  · intro h u hu
    obtain ⟨ha, best⟩ := (wins_iff _ _ _ _).mp h
    refine (wins_iff _ _ _ _).mpr ⟨ha, fun b hb => ?_⟩
    by_cases e : b = a
    · subst b; simp
    have pair := best b hb
    simp only [adverse, e, ite_false, ite_true] at pair
    have := hu b hb
    have := hu a ha
    exact ⟨by omega, fun _ => pair.2 (by omega)⟩

/-- A finite menu checker. Repeated bids do not affect the answer. -/
def certify (bids : List A) : Bool :=
  bids.contains a && bids.all fun b =>
    let u := adverse a lo hi
    decide (u b ≤ u a ∧ (u b = u a → priority b ≤ priority a))

theorem certify_iff (bids : List A) (ok : ∀ b ∈ bids, lo b ≤ hi b) :
    certify priority a lo hi bids = true ↔
      ∀ u : A → ℤ, (∀ b ∈ bids, lo b ≤ u b ∧ u b ≤ hi b) →
        wins priority {b | b ∈ bids} a u := by
  refine Iff.trans ?_ (all_wins_iff priority {b | b ∈ bids} a lo hi ok).symm
  rw [wins_iff]
  simp [certify, imp_iff_not_or]

/-- At the boundary only the priority winner is safe, even with equal score bounds. -/
example : certify (Function.Embedding.refl ℕ) 1 (fun _ => 5) (fun _ => 5) [0, 1] = true ∧
    certify (Function.Embedding.refl ℕ) 0 (fun _ => 5) (fun _ => 5) [0, 1] = false := by
  decide

end MathEconLib.Examples.Choice.IntervalAward
