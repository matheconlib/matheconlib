/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLib.Externalities.Permits
public import MathEconLibExamples.Externalities.Cap

import Mathlib.Tactic.NormNum

/-!
# A permit market for the two-firm cap

The two firms of `MathEconLibExamples.Externalities.Cap`, with a cap on total emissions implemented
by tradable permits; the two examples exercise the two ways complementary slackness can hold.

With the cap `b = 2`, each firm's response to a tax of `1` per unit is to emit `1`, a total of
`2`. The tax-to-permit lemma makes this a permit equilibrium for the cap `2` at the permit price
`1`, with the cap binding; the damage being zero, it reaches the cap at least total abatement
cost. With the cap `b = 5`, the permit price `0` suffices: each firm emits `2`, a total of `4`,
and one permit is left unused.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Externalities.Permits

open MathEconLib.Externalities.SupportingPrice MathEconLibExamples.Externalities.Cap

/-- Each firm's response to a tax of `1` per unit is to emit `1`. -/
theorem twoFirmCapProblem_isPriceResponse_tax :
    twoFirmCapProblem.IsPriceResponse ((1 : ℝ) • LinearMap.id) fun _ ↦ 1 := by
  simpa using twoFirmCapProblem_isPriceResponse (lam := 1) (by norm_num) (by norm_num)

/-- **Binding cap.** At the permit price `1`, each firm emitting `1` is a permit equilibrium under
the cap `2`. -/
theorem twoFirmCapProblem_isPermitEquilibrium :
    twoFirmCapProblem.IsPermitEquilibrium LinearMap.id 2 1 fun _ ↦ 1 := by
  convert twoFirmCapProblem_isPriceResponse_tax.isPermitEquilibrium_at_aggregate zero_le_one
    using 2
  norm_num [aggregate_twoFirmCapProblem]

/-- **Slack cap.** At the permit price `0`, each firm emitting `2` is a permit equilibrium under
the cap `5`. -/
theorem twoFirmCapProblem_isPermitEquilibrium_slack :
    twoFirmCapProblem.IsPermitEquilibrium LinearMap.id 5 0 fun _ ↦ 2 where
  isPriceResponse := by
    simpa using twoFirmCapProblem_isPriceResponse (lam := 0) (c := 2) (by norm_num) (by norm_num)
  price_nonneg := le_rfl
  le_cap := by norm_num [aggregate_twoFirmCapProblem]
  complementary_slackness := zero_mul _

/-- **Least cost.** The binding permit equilibrium maximizes total benefit among the profiles
meeting the cap. -/
theorem twoFirmCapProblem_isMaxOn_totalBenefit :
    IsMaxOn twoFirmCapProblem.totalBenefit (twoFirmCapProblem.capFeasibleProfiles LinearMap.id 2)
      fun _ ↦ 1 :=
  twoFirmCapProblem_isPermitEquilibrium.isMaxOn_totalBenefit

/-- The same statement in welfare form, the damage being zero. -/
theorem twoFirmCapProblem_mem_capWelfareMaximizers_permits :
    (fun _ ↦ (1 : ℝ)) ∈ twoFirmCapProblem.capWelfareMaximizers LinearMap.id 2 :=
  twoFirmCapProblem_isPermitEquilibrium.mem_capWelfareMaximizers_of_damage_const fun _ _ ↦ rfl

end MathEconLibExamples.Externalities.Permits
