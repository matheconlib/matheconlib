/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

import MathEconLib.ScoringRule

/-! # Public market scoring rule API -/

open BigOperators MeasureTheory MathEconLib

namespace MathEconLibTest.ScoringRuleMarket

variable {Ω : Type*} [MeasurableSpace Ω] {D : Set (ProbabilityMeasure Ω)} (S : ScoringRule D)

example (R Q : D) (y : Ω) : S.marketUpdate R Q y = S Q y - S R y :=
  S.marketUpdate_apply R Q y

example (R : D) (y : Ω) : S.marketUpdate R R y = 0 := by simp

example (hS : S.HasIntegrableScores) (R : D) : (S.marketUpdate R).HasIntegrableScores :=
  S.hasIntegrableScores_marketUpdate hS R

example (hS : S.HasIntegrableScores) (P R Q : D) :
    (S.marketUpdate R).expectedScore P Q = S.expectedScore P Q - S.expectedScore P R :=
  S.expectedScore_marketUpdate hS P R Q

example (hS : S.HasIntegrableScores) (P R Q : D) :
    (S.marketUpdate R).expectedScore P Q = S.regret P R - S.regret P Q :=
  S.expectedScore_marketUpdate_eq_regret_sub hS P R Q

example (hS : S.IsProper) (P R Q : D) :
    (S.marketUpdate R).expectedScore P Q ≤ (S.marketUpdate R).truthfulScore P :=
  (hS.marketUpdate R).expectedScore_le P Q

example (hS : S.IsStrictlyProper) (P R Q : D) (hQP : Q ≠ P) :
    (S.marketUpdate R).expectedScore P Q < (S.marketUpdate R).truthfulScore P :=
  (hS.marketUpdate R).expectedScore_lt P Q hQP

example (hS : S.IsProper) (P R : D) : (S.marketUpdate R).truthfulScore P = S.regret P R :=
  S.truthfulScore_marketUpdate hS.integrable P R

example (hS : S.IsProper) (P R : D) : 0 ≤ (S.marketUpdate R).truthfulScore P :=
  hS.truthfulScore_marketUpdate_nonneg P R

example {n : ℕ} (q : Fin (n + 1) → D) (y : Ω) :
    (∑ i : Fin n, S.marketUpdate (q i.castSucc) (q i.succ) y) =
      S (q (Fin.last n)) y - S (q 0) y :=
  S.sum_marketUpdate q y

example (q : Fin 1 → D) (y : Ω) :
    (∑ i : Fin 0, S.marketUpdate (q i.castSucc) (q i.succ) y) = 0 := by
  rw [S.sum_marketUpdate q y]
  simp

example {n : ℕ} (q : Fin (n + 1) → D) (y : Ω) (B : ℝ) (hB : ∀ Q : D, S Q y ≤ B) :
    (∑ i : Fin n, S.marketUpdate (q i.castSucc) (q i.succ) y) ≤ B - S (q 0) y :=
  S.sum_marketUpdate_le q y hB

example {n : ℕ} (q : Fin (n + 1) → D) (B : Ω → ℝ) (K : ℝ)
    (hB : ∀ Q : D, ∀ y, S Q y ≤ B y) (hK : ∀ y, B y - S (q 0) y ≤ K) (y : Ω) :
    (∑ i : Fin n, S.marketUpdate (q i.castSucc) (q i.succ) y) ≤ K :=
  S.sum_marketUpdate_le_of_bound q hB hK y

end MathEconLibTest.ScoringRuleMarket
