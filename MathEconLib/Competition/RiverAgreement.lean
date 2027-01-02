/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Compensation for river releases under uncertain flows

The two countries agree on a release in each observable state. The downstream country
pays the upstream country in a common currency. Each must weakly prefer compliance to
its outside option in every state. Enforcement is assumed. Probabilities are unnecessary.
-/

@[expose] public section

namespace MathEconLib.Competition.RiverAgreement

variable {S K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (states : Finset S) (cost benefit : S → K)

/-- The compensation schedule covers upstream costs, respects downstream willingness
to pay, and varies by at most the allowed amount across states. -/
def Agreement (payment : S → K) (width : K) : Prop :=
  (∀ i ∈ states, cost i ≤ payment i ∧ payment i ≤ benefit i) ∧
    ∀ i ∈ states, ∀ j ∈ states, payment i ≤ payment j + width

/-- Checking all pairs is sufficient. Cap each payment at the highest release cost. -/
theorem agreement_iff (hs : states.Nonempty) {width : K} (hw : 0 ≤ width) :
    (∃ p, Agreement states cost benefit p width) ↔
      (∀ i ∈ states, cost i ≤ benefit i) ∧
      ∀ i ∈ states, ∀ j ∈ states, cost i ≤ benefit j + width := by
  constructor
  · rintro ⟨p, hp, hv⟩
    exact ⟨fun i hi => (hp i hi).1.trans (hp i hi).2, fun i hi j hj =>
      (hp i hi).1.trans ((hv i hi j hj).trans (add_le_add (hp j hj).2 le_rfl))⟩
  · rintro ⟨hok, hpair⟩
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image states cost hs
    refine ⟨fun i => min (benefit i) (cost a), fun i hi =>
      ⟨le_min (hok i hi) (hmax i hi), min_le_left _ _⟩, ?_⟩
    intro i _ j hj
    refine (min_le_right (benefit i) (cost a)).trans ?_
    change cost a ≤ min (benefit j) (cost a) + width
    rcases le_total (benefit j) (cost a) with h | h
    · rw [min_eq_left h]
      exact hpair a ha j hj
    · rw [min_eq_right h]
      exact le_add_of_nonneg_right hw

omit [Field K] [IsStrictOrderedRing K] in
/-- A fixed transfer must cover the most expensive release even in the state with
the smallest downstream benefit. -/
theorem fixed_iff (hs : states.Nonempty) :
    (∃ t, ∀ i ∈ states, cost i ≤ t ∧ t ≤ benefit i) ↔
      ∀ i ∈ states, ∀ j ∈ states, cost i ≤ benefit j := by
  constructor
  · rintro ⟨t, ht⟩ i hi j hj
    exact (ht i hi).1.trans (ht j hj).2
  · intro h
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image states cost hs
    exact ⟨cost a, fun i hi => ⟨hmax i hi, h a ha i hi⟩⟩

/-- Two states certify the least allowable payment range simultaneously for every
nonnegative width. They need not be the same state. -/
theorem sharp_range (hs : states.Nonempty) (hok : ∀ i ∈ states, cost i ≤ benefit i) :
    ∃ a ∈ states, ∃ b ∈ states, ∀ width : K, 0 ≤ width →
      ((∃ p, Agreement states cost benefit p width) ↔
        max 0 (cost a - benefit b) ≤ width) := by
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image states cost hs
  obtain ⟨b, hb, hmin⟩ := Finset.exists_max_image states (fun i => -benefit i) hs
  refine ⟨a, ha, b, hb, ?_⟩
  intro width hw
  rw [agreement_iff states cost benefit hs hw, max_le_iff]
  constructor
  · rintro ⟨_, hp⟩
    exact ⟨hw, by linarith only [hp a ha b hb]⟩
  · rintro ⟨_, h⟩
    exact ⟨hok, fun i hi j hj => by linarith only [hmax i hi, hmin j hj, h]⟩

-- Each state has a surplus, but a fixed treaty payment fails.
example :
    (∃ p, Agreement {true, false} (fun i => if i then 2 else 7)
      (fun i => if i then 4 else 10) p (3 : ℚ)) ∧
    ¬ (∃ p, Agreement {true, false} (fun i => if i then 2 else 7)
      (fun i => if i then 4 else 10) p (2 : ℚ)) := by
  rw [agreement_iff _ _ _ (by simp) (by norm_num), agreement_iff _ _ _ (by simp) (by norm_num)]
  norm_num

end MathEconLib.Competition.RiverAgreement
