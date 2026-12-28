/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples.FairBitPrice

/-! # Information prices at and above the zero-budget boundary -/

open MathEconLib.Probability MathEconLib.BudgetPrice MathEconLib.Decision.Channel
open MathEconLib.Examples.FairBitPrice

-- Value duality and existence of a finite price are distinct assertions.
example : ∃ K, PricedOptimum (information prior) (average prior guess) 0 K ∧
    ∀ p, ¬ Supports (information prior) (average prior guess) 0 K p := by
  obtain ⟨K, hk⟩ := information_budget prior guess (C := 0) le_rfl
  exact ⟨K, hk, no_finite_price K⟩

-- On exactly the same decision problem every strictly positive budget has a least price.
example {C : ℝ} (hC : 0 < C) :
    ∃ K p, Supports (information prior) (average prior guess) C K p ∧
      dual (information prior) (average prior guess) C p = average prior guess K ∧
      ∀ q, Supports (information prior) (average prior guess) C K q → p ≤ q :=
  least_information_price prior guess hC

-- The rate formula used by forecast clients does not require strict feasibility.
example {S A : Type*} [Fintype S] [Fintype A] (π : FinDist S) (d : S → A → ℝ)
    {D : ℝ} (feas : ∃ K, average π d K ≤ D) :
    ∃ K, average π d K ≤ D ∧
      (∀ L, average π d L ≤ D → information π K ≤ information π L) ∧
      IsLUB ((fun p ↦ -dual (average π d) (fun L ↦ -information π L) D p) '' Set.Ici 0)
        (information π K) :=
  rate_distortion_lub π d feas
