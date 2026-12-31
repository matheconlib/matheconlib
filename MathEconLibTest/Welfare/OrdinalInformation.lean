/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Welfare.OrdinalInformation
import Mathlib.Tactic.NormNum

/-! A pooled choice can reverse without changing any statewise ordinal
ordering. A separate reported-score rule also admits a profitable overstatement. -/

@[expose] public noncomputable section

namespace MathEconLibTest.Welfare.OrdinalInformation

open MathEconLib.Probability MathEconLib.Preferences
open MathEconLib.Welfare.OrdinalInformation

/-- Two equally likely states. -/
def prior : FinDist Bool := FinDist.uniform

/-- Both states favor their matching action, with greater intensity in the second. -/
def score₁ (s a : Bool) : ℝ := if a = s then (if s then 2 else 1) else 0

/-- The same state ranking, with greater intensity in the first. -/
def score₂ (s a : Bool) : ℝ := if a = s then (if s then 1 else 2) else 0

theorem same_state_orders (s : Bool) :
    (Preference.ofUtility (score₁ s)).IsRepresentedBy (score₂ s) := by
  intro a b
  change score₁ s a ≤ score₁ s b ↔ score₂ s a ≤ score₂ s b
  cases s <;> cases a <;> cases b <;> norm_num [score₁, score₂]

theorem pooled_score₁ (a : Bool) :
    prior.expect (fun s => score₁ s a) = if a then 1 else 1/2 := by
  rw [FinDist.expect_eq_sum, Fintype.univ_bool]
  cases a <;> norm_num [prior, FinDist.uniform_pmf, score₁]

theorem pooled_score₂ (a : Bool) :
    prior.expect (fun s => score₂ s a) = if a then 1/2 else 1 := by
  rw [FinDist.expect_eq_sum, Fintype.univ_bool]
  cases a <;> norm_num [prior, FinDist.uniform_pmf, score₂]

theorem pooled_reversal :
    prior.expect (fun s => score₁ s false) < prior.expect (fun s => score₁ s true) ∧
    prior.expect (fun s => score₂ s true) < prior.expect (fun s => score₂ s false) := by
  rw [pooled_score₁, pooled_score₁, pooled_score₂, pooled_score₂]
  norm_num

theorem revealed_optimal (s a : Bool) :
    score₁ s a ≤ score₁ s s ∧ score₂ s a ≤ score₂ s s := by
  cases s <;> cases a <;> norm_num [score₁, score₂]

theorem revealed_value :
    prior.expect (fun s => score₁ s s) = 3/2 ∧
      prior.expect (fun s => score₂ s s) = 3/2 := by
  constructor <;> rw [FinDist.expect_eq_sum, Fintype.univ_bool] <;>
    norm_num [prior, FinDist.uniform_pmf, score₁, score₂]

/-- The fully revealing policy chooses feasible actions and weakly dominates either
pooled decision for the fixed first score. -/
theorem feasible_revelation_gain (a : Bool) :
    prior.expect (fun s => score₁ s a) ≤ prior.expect (fun s => score₁ s s) := by
  have h := fixed_score_refinement prior FinDist.pure score₁ Set.univ a
    (fun r => ⟨r, Set.mem_univ r⟩) (Set.mem_univ a) fun r b _ => by
      simpa only [FinDist.expect_pure] using (revealed_optimal r b).1
  simpa only [FinDist.finMixture_pure_right, FinDist.expect_pure] using h

/-- The second state is irrelevant when it has zero probability. -/
theorem null_state_ordinal_robust :
    ∀ v : Bool → Bool → ℝ,
      (∀ s, (Preference.ofUtility (score₁ s)).IsRepresentedBy (v s)) →
      ∀ b ∈ (Set.univ : Set Bool),
      (FinDist.pure false).expect (fun s => v s b) ≤
        (FinDist.pure false).expect (fun s => v s false) := by
  apply (ordinal_robust_iff (FinDist.pure false) score₁ Set.univ false).mpr
  intro s hs b _
  cases s
  · exact (revealed_optimal false b).1
  · have hz : (FinDist.pure false).pmf true = 0 := by
      simp
    rw [hz] at hs
    exact (lt_irrefl _ hs).elim

/-- Agent one's reported utility is r for true, zero for false. -/
def reported₁ (r : ℝ) (a : Bool) : ℝ := if a then r else 0

/-- Agent two's utility is zero for true, two for false. -/
def reported₂ (a : Bool) : ℝ := if a then 0 else 2

/-- No-transfer rule: maximize the sum of reported scores, breaking ties toward false. -/
def choice (r : ℝ) : Bool := decide (2 < r)

theorem choice_maximizes (r : ℝ) (a : Bool) :
    reported₁ r a + reported₂ a ≤ reported₁ r (choice r) + reported₂ (choice r) := by
  by_cases h : 2 < r
  · cases a <;> simp [choice, h, reported₁, reported₂, h.le]
  · have hr : r ≤ 2 := le_of_not_gt h
    cases a <;> simp [choice, h, reported₁, reported₂, hr]

theorem profitable_ordinal_preserving_overstatement :
    (Preference.ofUtility (reported₁ 1)).IsRepresentedBy (reported₁ 3) ∧
      reported₁ 1 (choice 1) < reported₁ 1 (choice 3) := by
  constructor
  · intro a b
    change reported₁ 1 a ≤ reported₁ 1 b ↔ reported₁ 3 a ≤ reported₁ 3 b
    cases a <;> cases b <;> norm_num [reported₁]
  · norm_num [reported₁, choice]

end MathEconLibTest.Welfare.OrdinalInformation
