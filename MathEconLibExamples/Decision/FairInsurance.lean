/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Decision.FairInsurance
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Fair insurance: worked example

Initial wealth is 100 and the only positive loss is 40 with probability
1/4. Half coverage gives wealth 75 or 95; full coverage gives 90 with
certainty. The fair-insurance theorem compares their expected log utilities.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Decision.FairInsuranceExamples

/-- The positive loss occurs with probability one quarter. -/
noncomputable def lossLaw : FinDist (Fin 2) :=
  FinDist.mixture ⟨1 / 4, by norm_num, by norm_num⟩ (FinDist.pure 0) (FinDist.pure 1)

/-- The two loss outcomes. -/
def loss : Fin 2 → ℝ := ![40, 0]

/-- The fraction covered by the partial policy. -/
noncomputable def halfCoverage : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The expected loss is 10. -/
theorem expected_loss : lossLaw.expect loss = 10 := by
  norm_num [lossLaw, loss, FinDist.expect_mixture, FinDist.expect_pure, smul_eq_mul]

/-- Half coverage leaves wealth 75 when the loss occurs. -/
theorem half_wealth_loss : fairInsuranceWealth lossLaw loss 100 halfCoverage 0 = 75 := by
  unfold fairInsuranceWealth
  rw [expected_loss]
  norm_num [halfCoverage, loss]

/-- Half coverage leaves wealth 95 in the no-loss state. -/
theorem half_wealth_no_loss : fairInsuranceWealth lossLaw loss 100 halfCoverage 1 = 95 := by
  unfold fairInsuranceWealth
  rw [expected_loss]
  norm_num [halfCoverage, loss]

/-- The partial policy and full insurance both have mean final wealth 90. -/
theorem half_wealth_mean :
    lossLaw.expect (fairInsuranceWealth lossLaw loss 100 halfCoverage) = 90 := by
  rw [expect_fairInsuranceWealth, expected_loss]
  norm_num

/-- Full coverage at the fair premium yields certain wealth 90. -/
theorem full_wealth (a : Fin 2) : fairInsuranceWealth lossLaw loss 100 1 a = 90 := by
  rw [fairInsuranceWealth_full, expected_loss]
  norm_num

/-- The theorem gives the expected log-utility comparison for this pair of policies. -/
theorem half_log_utility_le_full :
    lossLaw.expect (Real.log ∘ fairInsuranceWealth lossLaw loss 100 halfCoverage) ≤
      Real.log 90 := by
  have h := expect_utility_le_fullInsurance lossLaw loss 100 halfCoverage
    strictConcaveOn_log_Ioi.concaveOn (by
      intro a _
      fin_cases a
      · change 0 < fairInsuranceWealth lossLaw loss 100 halfCoverage 0
        rw [half_wealth_loss]
        norm_num
      · change 0 < fairInsuranceWealth lossLaw loss 100 halfCoverage 1
        rw [half_wealth_no_loss]
        norm_num)
  simpa only [Function.comp_def, full_wealth, FinDist.expect_const] using h

/-- Half coverage leaves two distinct positive wealth levels, so strict concavity
makes full coverage strictly preferable for log utility. -/
theorem half_log_utility_lt_full :
    lossLaw.expect (Real.log ∘ fairInsuranceWealth lossLaw loss 100 halfCoverage) <
      Real.log 90 := by
  have h := strictConcaveOn_log_Ioi.2
    (show (75 : ℝ) ∈ Set.Ioi 0 by norm_num [Set.mem_Ioi])
    (show (95 : ℝ) ∈ Set.Ioi 0 by norm_num [Set.mem_Ioi])
    (by norm_num) (show (0 : ℝ) < 1 / 4 by norm_num)
    (show (0 : ℝ) < 3 / 4 by norm_num) (by norm_num)
  conv_lhs => arg 1; unfold lossLaw
  rw [FinDist.expect_mixture, FinDist.expect_pure, FinDist.expect_pure,
    Function.comp_apply, Function.comp_apply, half_wealth_loss, half_wealth_no_loss]
  norm_num [smul_eq_mul] at h ⊢
  exact h

end MathEconLib.Decision.FairInsuranceExamples
