/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathEconLibExamples.Probability.RareClaimDensity

/-!
# Regression tests for martingale uniqueness and the pricing of a claim

Test the example with a half-open price interval. The trading span is dense under one equivalent
martingale law and not under another.
-/

open MeasureTheory Set MathEconLib.Examples.RareClaims

namespace MathEconLibTest.MartingaleUniquenessExamples

example : Dense (information.tradingSpan asset law : Set (Lp ℝ 1 law)) ∧
    ¬∃! M : Measure ℕ, IsProbabilityMeasure M ∧ M ≪ law ∧ law ≪ M ∧
       ∀ n, Martingale (asset n) information M :=
  ⟨dense_law, nonunique⟩

example : {a : ℝ | ∃ M : Measure ℕ, IsProbabilityMeasure M ∧ M ≪ law ∧ law ≪ M ∧
    (∀ n, Martingale (asset n) information M) ∧ M.real {0} = a} = Ioc 0 (1 / 2) :=
  prices

example : ∃ M : Measure ℕ, ∃ _ : IsProbabilityMeasure M, M ≪ law ∧ law ≪ M ∧
    (∀ n, Martingale (asset n) information M) ∧ M.real {0} = 1 / 4 ∧
    ¬Dense (information.tradingSpan asset M : Set (Lp ℝ 1 M)) := by
  have hp : (1 / 4 : ℝ) ∈ Ioc 0 (1 / 2) := by constructor <;> norm_num
  rw [← prices] at hp
  obtain ⟨M, hM, h₁, h₂, hm, he⟩ := hp
  refine ⟨M, hM, h₁, h₂, hm, he, fun hd ↦ ?_⟩
  rw [(dense_iff_eq_law h₂ hm).mp hd, law_zero] at he
  norm_num at he

end MathEconLibTest.MartingaleUniquenessExamples
