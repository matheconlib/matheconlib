/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith

/-!
# Build, reserve or wait for climate forecasts

The planner can build now, retain emergency capacity at a fee, or wait and buy
protection on the spot market. The last two choices lead to the same sequence of
forecasts but different deployment prices. Deploying once ends all further losses.
Before the deadline, deferral incurs one period of damage. At the deadline, declining
protection leaves the terminal loss. All amounts are present values.

The finite backward induction follows R. Bellman (1957), *Dynamic Programming*.
Here a policy observes the list of past reports and the current state. The state
must summarize the law of the next report and current costs. It may include the date.

* `optimalPolicy_cost` and `value_le_policyCost` verify the response to each report.
* `initial_iff` compares the three initial decisions against every attainable bill.
* `premium_bound` bounds the value of retaining capacity independently of horizon.
-/

@[expose] public section

namespace MathEconLib.Welfare.ClimateAdaptation

open MathEconLib.Probability

variable {S : Type*} [Fintype S]

/-- Exogenous forecast process and losses if the planner defers protection.
The initial forecast is observed after the build or reservation decision. -/
structure Outlook (S : Type*) [Fintype S] where
  /-- Distribution of the first report. -/
  first : FinDist S
  /-- Distribution of the next report after deferral. -/
  next : S → FinDist S
  /-- Damage incurred while waiting for the next report. -/
  delay : S → ℝ
  /-- Remaining damage if still unprotected at the deadline. -/
  loss : S → ℝ

variable (m : Outlook S) (price : S → ℝ)

/-- Expected remaining cost after a report with n further updates available. -/
noncomputable def value : ℕ → S → ℝ
  | 0, s => min (price s) (m.loss s)
  | n + 1, s => min (price s) (m.delay s + (m.next s).expect (value n))

/-- A policy observes past reports in chronological order and the current report.
True means deploy now. Deferral passes the current report to the next decision. -/
noncomputable def policyCost : ℕ → (List S → S → Bool) → S → ℝ
  | 0, π, s => if π [] s then price s else m.loss s
  | n + 1, π, s => if π [] s then price s else
      m.delay s + (m.next s).expect (policyCost n (fun h => π (s :: h)))

/-- Deploy on ties. The number of observed reports determines the remaining horizon. -/
noncomputable def optimalPolicy : ℕ → List S → S → Bool
  | 0, _, s => decide (price s ≤ m.loss s)
  | n + 1, [], s => decide (price s ≤ m.delay s + (m.next s).expect (value m price n))
  | n + 1, _ :: h, s => optimalPolicy n h s

/-- No policy using the observed history can improve on the recursion. -/
theorem value_le_policyCost (n : ℕ) (π : List S → S → Bool) (s : S) :
    value m price n s ≤ policyCost m price n π s := by
  induction n generalizing π s with
  | zero =>
    rw [value, policyCost]
    split
    · exact min_le_left _ _
    · exact min_le_right _ _
  | succ n ih =>
    rw [value, policyCost]
    split
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans
        (add_le_add le_rfl ((m.next s).expect_mono _ _ (ih _)))

/-- One policy attains the recursion simultaneously for every initial report. -/
theorem optimalPolicy_cost (n : ℕ) (s : S) :
    policyCost m price n (optimalPolicy m price n) s = value m price n s := by
  induction n generalizing s with
  | zero => simp [policyCost, optimalPolicy, value, min_def]
  | succ n ih =>
    have he : (fun h => optimalPolicy m price (n + 1) (s :: h)) = optimalPolicy m price n := by
      funext h t
      rw [optimalPolicy]
    rw [policyCost, he, funext ih, value]
    simp [optimalPolicy, min_def]

/-- Optimized expected response cost before the first report, excluding the retainer. -/
noncomputable def response (n : ℕ) : ℝ := m.first.expect (value m price n)

variable (reserve spot : S → ℝ) (n : ℕ) (build fee : ℝ)

/-- Attainable initial bills. Construction ends exposure immediately. The fee buys
the reserved price schedule and is due even if protection is never deployed. -/
def bills : Set ℝ := {z | z = build ∨
  (∃ π, z = fee + m.first.expect (policyCost m reserve n π)) ∨
  ∃ π, z = m.first.expect (policyCost m spot n π)}

private theorem least_bill_iff {z : ℝ} (hz : z ∈ bills m reserve spot n build fee) :
    IsLeast (bills m reserve spot n build fee) z ↔
      z ≤ build ∧ z ≤ fee + response m reserve n ∧ z ≤ response m spot n := by
  constructor
  · intro h
    refine ⟨h.2 (Or.inl rfl), h.2 (Or.inr (Or.inl ⟨optimalPolicy m reserve n, ?_⟩)),
      h.2 (Or.inr (Or.inr ⟨optimalPolicy m spot n, ?_⟩))⟩
    · rw [funext (optimalPolicy_cost m reserve n), response]
    · rw [funext (optimalPolicy_cost m spot n), response]
  · rintro ⟨hb, hr, hw⟩
    refine ⟨hz, ?_⟩
    rintro _ (rfl | ⟨π, rfl⟩ | ⟨π, rfl⟩)
    · exact hb
    · exact hr.trans (add_le_add le_rfl
        (m.first.expect_mono _ _ (value_le_policyCost m reserve n π)))
    · exact hw.trans (m.first.expect_mono _ _ (value_le_policyCost m spot n π))

/-- Exact tests for building, reserving and waiting, respectively, allowing ties.
The retainer must clear both the construction and spot alternatives. The tests
apply to any finite horizon and signed present-value costs. -/
theorem initial_iff :
    let R := response m reserve n
    let W := response m spot n
    let C := bills m reserve spot n build fee
    (IsLeast C build ↔ build ≤ min (fee + R) W) ∧
    (IsLeast C (fee + R) ↔ fee ≤ min build W - R) ∧
    (IsLeast C W ↔ W ≤ build ∧ W - R ≤ fee) := by
  have hb : build ∈ bills m reserve spot n build fee := Or.inl rfl
  have hr : fee + response m reserve n ∈ bills m reserve spot n build fee := by
    refine Or.inr (Or.inl ⟨optimalPolicy m reserve n, ?_⟩)
    rw [funext (optimalPolicy_cost m reserve n), response]
  have hw : response m spot n ∈ bills m reserve spot n build fee := by
    refine Or.inr (Or.inr ⟨optimalPolicy m spot n, ?_⟩)
    rw [funext (optimalPolicy_cost m spot n), response]
  simp only [least_bill_iff _ _ _ _ _ _ hb, least_bill_iff _ _ _ _ _ _ hr,
    least_bill_iff _ _ _ _ _ _ hw, le_sub_iff_add_le, sub_le_iff_le_add, le_min_iff,
    le_refl, true_and, and_true]

private theorem expect_bounds (p : FinDist S) {f g : S → ℝ} {D : ℝ}
    (h : ∀ s, f s ≤ g s ∧ g s ≤ D + f s) :
    p.expect f ≤ p.expect g ∧ p.expect g ≤ D + p.expect f := by
  refine ⟨p.expect_mono _ _ fun s => (h s).1, ?_⟩
  rw [← p.expect_const_add]
  exact p.expect_mono _ _ fun s => (h s).2

/-- If the reserved deployment discount is between zero and D in every state,
the gross savings before fees lie in the same interval, however many reports
remain. The bound does not accumulate because deployment ends exposure. -/
theorem premium_bound {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ s, reserve s ≤ spot s ∧ spot s ≤ D + reserve s) :
    response m spot n - response m reserve n ∈ Set.Icc 0 D := by
  have hv (k : ℕ) (s : S) : value m reserve k s ≤ value m spot k s ∧
      value m spot k s ≤ D + value m reserve k s := by
    induction k generalizing s with
    | zero =>
      rw [value, value, add_min]
      exact ⟨min_le_min (h s).1 le_rfl, min_le_min (h s).2 (le_add_of_nonneg_left hD)⟩
    | succ k ih =>
      obtain ⟨hl, hu⟩ := expect_bounds (m.next s) ih
      rw [value, value, add_min]
      exact ⟨min_le_min (h s).1 (add_le_add le_rfl hl),
        min_le_min (h s).2 (by linarith only [hu])⟩
  obtain ⟨hl, hu⟩ := expect_bounds m.first (hv n)
  exact ⟨sub_nonneg.mpr hl, sub_le_iff_le_add.mpr hu⟩

/-- At the deadline a finer warning can only lower expected response cost at
a fixed deployment price. The coarse forecast uses the mixture of the conditional
damage laws. The planner may ignore the extra information. -/
theorem warning_le {Ω : Type*} [Fintype Ω] (reports : FinDist S)
    (posterior : S → FinDist Ω) (damage : Ω → ℝ) (a : ℝ) :
    reports.expect (fun s => min a ((posterior s).expect damage)) ≤
      min a ((reports.finMixture posterior).expect damage) := by
  rw [FinDist.expect_finMixture]
  refine le_min ?_ (reports.expect_mono _ _ fun _ => min_le_right _ _)
  exact (reports.expect_mono _ (fun _ => a) fun _ => min_le_left _ _).trans_eq
    (reports.expect_const a)

private theorem expect_lt_iff (p : FinDist S) (f g : S → ℝ) (h : ∀ s, f s ≤ g s) :
    p.expect f < p.expect g ↔ ∃ s, 0 < p.pmf s ∧ f s < g s := by
  constructor
  · intro he
    by_contra hn
    exact he.not_ge (p.expect_mono_of_support _ _ fun s hs =>
      le_of_not_gt fun hlt => hn ⟨s, (Finset.mem_filter.mp hs).2, hlt⟩)
  · rintro ⟨s, hs, hlt⟩
    rw [← sub_pos, ← FinDist.expect_sub, FinDist.expect_eq_sum]
    simp only [smul_eq_mul]
    exact Finset.sum_pos' (fun t _ => mul_nonneg (p.nonneg t) (sub_nonneg.mpr (h t)))
      ⟨s, Finset.mem_univ _, mul_pos hs (sub_pos.mpr hlt)⟩

/-- A final warning strictly reduces expected cost at a fixed deployment price
exactly when conditional mean damage falls strictly on both sides of that price
on positive-probability reports. A tie alone cannot create value. -/
theorem warning_lt_iff {Ω : Type*} [Fintype Ω] (reports : FinDist S)
    (posterior : S → FinDist Ω) (damage : Ω → ℝ) (a : ℝ) :
    reports.expect (fun s => min a ((posterior s).expect damage)) <
      min a ((reports.finMixture posterior).expect damage) ↔
      (∃ s, 0 < reports.pmf s ∧ (posterior s).expect damage < a) ∧
      (∃ t, 0 < reports.pmf t ∧ a < (posterior t).expect damage) := by
  rw [FinDist.expect_finMixture, lt_min_iff]
  have hl := expect_lt_iff reports (fun s => min a ((posterior s).expect damage))
    (fun _ => a) (fun _ => min_le_left _ _)
  rw [reports.expect_const] at hl
  rw [hl, expect_lt_iff reports _ _ (fun _ => min_le_right _ _)]
  simp only [min_lt_iff, lt_self_iff_false, false_or, or_false]

end MathEconLib.Welfare.ClimateAdaptation
