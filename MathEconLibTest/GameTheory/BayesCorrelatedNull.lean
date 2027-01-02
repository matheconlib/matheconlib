/-
Copyright (c) 2026 Arthur Freitas Ramos, Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, Yuanhongde Wang
-/
module

import MathEconLibExamples.GameTheory.BayesCorrelated

/-!
# Off-support decision rows

Use the two-state decision problem to change a single normalized recommendation row. A null
signal profile preserves the statewise law. A zero-prior state preserves the ex-ante law even
when the statewise law changes.
-/

noncomputable section

-- The modified decision rows are local test fixtures.
set_option linter.privateModule false

open MathEconLib.GameTheory.BayesCorrelated MathEconLib.Probability
open MathEconLibExamples.GameTheory.BayesCorrelated
open MathEconLibExamples.GameTheory.BayesCorrelated.Decision

namespace MathEconLibTest.GameTheory.BayesCorrelated.Null

private def replaceRow (ω₀ : Bool) (t₀ : Unit → Bool) (row : FinDist (Unit → Fin 3))
    (ω : Bool) (t : Unit → Bool) : FinDist (Unit → Fin 3) :=
  if ω = ω₀ ∧ t = t₀ then row else recommend 0 ω t

/-- The revealing signal is true only in the right state. Changing its row in the left state
preserves every statewise signal–recommendation weight. -/
private lemma null_signal_statewise (row : FinDist (Unit → Fin 3)) (ω : Bool)
    (t : Unit → Bool) (a : Unit → Fin 3) :
    OriginalSignal.signals ω t * replaceRow false (fun _ ↦ true) row ω t a =
      OriginalSignal.signals ω t * recommend 0 ω t a := by
  by_cases h : ω = false ∧ t = fun _ ↦ true
  · obtain ⟨rfl, rfl⟩ := h
    norm_num [OriginalSignal.signals, funext_iff]
  · simp [replaceRow, h]

example :
    let t : Unit → Bool := fun _ ↦ true
    (FinDist.uniform : FinDist Bool) false = 1 / 2 ∧
      OriginalSignal.signals false t = 0 ∧ OriginalSignal.signals true t = 1 := by
  norm_num [OriginalSignal.signals, funext_iff]

example (row : FinDist (Unit → Fin 3)) :
    exAnteLaw FinDist.uniform OriginalSignal.signals (replaceRow false (fun _ ↦ true) row) =
      exAnteLaw FinDist.uniform OriginalSignal.signals (recommend 0) := by
  apply FinDist.ext
  rintro ⟨ω, t, a⟩
  simp only [FinDist.pmf_eq_coe, exAnteLaw_apply, mul_assoc, null_signal_statewise]

example (row : FinDist (Unit → Fin 3)) :
    exAnteLaw (FinDist.pure false) signals (replaceRow true (fun _ ↦ false) row) =
      exAnteLaw (FinDist.pure false) signals (recommend 0) := by
  apply FinDist.ext
  rintro ⟨ω, t, a⟩
  cases ω <;> simp [replaceRow]

-- At the right state's supported signal, replacing B by C raises the statewise mass on C to one.
example :
    let t : Unit → Bool := fun _ ↦ false
    let c : Unit → Fin 3 := fun _ ↦ 2
    (FinDist.pure false : FinDist Bool) true = 0 ∧
      signals true t * recommend 0 true t c = 0 ∧
      signals true t * replaceRow true t (FinDist.pure c) true t c = 1 := by
  norm_num [signals, recommend, replaceRow, funext_iff]

-- The A/B rule is not obedient. All optimal responses switch A to C and keep B;
-- no restriction is needed on the unused signal or on recommendation C.
example (d : Bool → Fin 3 → Fin 3) :
    IsMaxOn (fun e ↦ (responseGame game FinDist.uniform signals (recommend 0)).payoff ()
      (Function.update (fun _ _ r ↦ r) () e)) Set.univ d ↔
      d false 0 = 2 ∧ d false 1 = 1 := by
  refine (isMaxOn_response_payoff_iff game FinDist.uniform signals (recommend 0) () d).trans ?_
  have left (b : Fin 3) :
      obedienceSlack game FinDist.uniform signals (recommend 0) () false 0 b =
        (2 - (game false).payoff () (fun _ ↦ b)) / 2 := by
    simp only [obedienceSlack_eq_expect, signals, recommend, FinDist.expect_pure]
    norm_num [FinDist.expect_eq_sum, Fintype.sum_bool, game]
    ring
  have right (b : Fin 3) :
      obedienceSlack game FinDist.uniform signals (recommend 0) () false 1 b =
        (2 - (game true).payoff () (fun _ ↦ b)) / 2 := by
    simp only [obedienceSlack_eq_expect, signals, recommend, FinDist.expect_pure]
    norm_num [FinDist.expect_eq_sum, Fintype.sum_bool, game]
    ring
  constructor
  · intro h
    constructor
    · have h₂ := h false 0 2
      rw [left, left] at h₂
      generalize d false 0 = a at h₂ ⊢
      fin_cases a <;> norm_num [game] at h₂
      rfl
    · have h₁ := h false 1 1
      rw [right, right] at h₁
      generalize d false 1 = a at h₁ ⊢
      fin_cases a <;> norm_num [game] at h₁
      rfl
  · rintro ⟨h₀, h₁⟩ s r b
    cases s
    · rcases show r = 0 ∨ r = 1 ∨ r = 2 by omega with rfl | rfl | rfl
      · rw [left, left, h₀]
        fin_cases b <;> norm_num [game]
      · rw [right, right, h₁]
        fin_cases b <;> norm_num [game]
      · rw [null_recommendation_slack, null_recommendation_slack]
    · rw [null_signal_slack, null_signal_slack]

-- Recommending C and B restores Nash, but changing the response only at the
-- unused signal still leaves payoff unchanged.
example :
    let R := responseGame game FinDist.uniform signals (recommend 2)
    R.IsNash (fun _ _ r ↦ r) ∧ ¬ R.IsStrictNash (fun _ _ r ↦ r) := by
  refine ⟨efficient_follow_isNash, fun h ↦ ?_⟩
  have hpos := (isStrictNash_follow_iff ..).mp h () true 0 1 (by decide)
  exact hpos.ne' (null_signal_slack 2 0 1)

-- In the coordination game, each off-diagonal switch costs one quarter.
example :
    (responseGame Coordination.game (FinDist.pure ()) Coordination.signals
      (fun _ _ ↦ Coordination.joint)).IsStrictNash (fun _ _ r ↦ r) := by
  rw [isStrictNash_follow_iff]
  rintro i ⟨⟩ r b hb
  norm_num [Coordination.local_slack, hb]

end MathEconLibTest.GameTheory.BayesCorrelated.Null
