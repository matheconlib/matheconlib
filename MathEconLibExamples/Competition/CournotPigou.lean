/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Competition.Cournot.Pigou
import Mathlib.Tactic.NormNum

/-!
# Joint correction in duopoly

With intercept seven, unit demand slope, production cost one and marginal
pollution damage two, the social optimum is four units total. A pollution
tax of two yields only 8/3 units at the native symmetric Nash equilibrium.
A joint correction of zero yields the efficient allocation in this example.
The exact welfare loss under pollution-only pricing is 8/9.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.CournotPigou

open MathEconLib.Competition.Cournot
open MathEconLib.Competition.Cournot.PigouBridge
open MathEconLib.GameTheory
open scoped BigOperators

/-- The market-power term exactly cancels the pollution charge here. -/
theorem charges :
    correctiveCharge 2 7 1 1 2 = 0 ∧ efficientQuantity 2 7 1 1 2 = 2 := by
  norm_num [correctiveCharge, efficientQuantity, efficientTotal]

/-- Corrected price is an actual native Cournot Nash equilibrium and attains
native Pigou welfare at quantities (2,2). -/
theorem efficient_nash :
    (game 2 7 1 1).IsNash (fun _ => ⟨2, by norm_num⟩) ∧
      (fun _ : Fin 2 => (2 : ℝ)) ∈ (welfareProblem 2 7 1 1 2).welfareMaximizers := by
  constructor
  · convert symmetricProfile_isNash 2 7 1 1 (by norm_num) (by norm_num) using 1
    funext i
    apply Subtype.ext
    norm_num [symmetricProfile, symmetricQuantity]
  · simpa only [charges.2] using efficient_profile_optimal 2 7 1 1 2
      (by decide) (by norm_num) (by norm_num)

/-- The environmental tax alone remains Nash but leaves lost surplus. -/
theorem pollution_nash :
    (game 2 7 1 3).IsNash (fun _ => ⟨4 / 3, by norm_num⟩) := by
  convert symmetricProfile_isNash 2 7 1 3 (by norm_num) (by norm_num) using 1
  funext i
  apply Subtype.ext
  norm_num [symmetricProfile, symmetricQuantity]

/-- The exact native welfare loss is eight ninths. -/
theorem exact_loss :
    (welfareProblem 2 7 1 1 2).welfare (fun _ => 2) -
      (welfareProblem 2 7 1 1 2).welfare (fun _ => 4 / 3) = 8 / 9 := by
  have h := pollution_only_loss 2 7 1 1 2 (by decide) (by norm_num)
  norm_num [efficientQuantity, efficientTotal, symmetricQuantity] at h
  exact h

/-- A smaller pollution damage requires a subsidy rather than a positive tax. -/
theorem subsidy_example : correctiveCharge 2 7 1 1 1 = -3 / 2 := by
  norm_num [correctiveCharge, efficientQuantity, efficientTotal]

/-- At zero net margin the corrective and pollution-only charges agree. -/
theorem zero_margin_example :
    correctiveCharge 2 3 1 1 2 = 2 ∧ symmetricQuantity 2 3 1 3 = 0 := by
  simpa only [show (1 : ℝ) + 2 = 3 by norm_num] using zero_margin 2 3 1 1 2 (by norm_num)

end MathEconLibExamples.CournotPigou
