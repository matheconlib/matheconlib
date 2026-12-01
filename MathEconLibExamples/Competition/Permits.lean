/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLib.Competition.Permits
public import MathEconLibExamples.Competition.Cap

import Mathlib.Tactic.NormNum

/-!
# A permit market for the two-firm cap

The two firms of `MathEconLibExamples.Competition.Cap`, with the cap `b = 2` on total emissions,
implemented by tradable permits. At the permit price `1` each firm emits `1`: the market clears
with the cap binding, so the profile is a permit equilibrium. It is also the response to a tax of
`1` per unit, and, the damage being zero, it reaches the cap at least total abatement cost.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Competition.Permits

open MathEconLib.Competition.SupportingPrice MathEconLibExamples.Competition.Cap

/-- At the permit price `1`, each firm emitting `1` is a permit equilibrium under the cap `2`. -/
theorem twoFirmCapProblem_isPermitEquilibrium :
    twoFirmCapProblem.IsPermitEquilibrium LinearMap.id 2 1 fun _ ↦ 1 where
  isPriceResponse := by
    simpa using twoFirmCapProblem_isPriceResponse (lam := 1) (by norm_num) (by norm_num)
  price_nonneg := zero_le_one
  le_cap := by norm_num [aggregate_twoFirmCapProblem]
  complementary_slackness := by norm_num [aggregate_twoFirmCapProblem]

/-- The permit equilibrium is the response to a tax of `1` per unit. -/
theorem twoFirmCapProblem_isPriceResponse_tax :
    twoFirmCapProblem.IsPriceResponse ((1 : ℝ) • LinearMap.id) fun _ ↦ 1 :=
  twoFirmCapProblem_isPermitEquilibrium.isPriceResponse

/-- **Least cost.** The permit equilibrium maximizes total benefit among the profiles meeting the
cap. -/
theorem twoFirmCapProblem_mem_capWelfareMaximizers_permits :
    (fun _ ↦ (1 : ℝ)) ∈ twoFirmCapProblem.capWelfareMaximizers LinearMap.id 2 :=
  twoFirmCapProblem_isPermitEquilibrium.mem_capWelfareMaximizers_of_damage_const fun _ _ ↦ rfl

end MathEconLibExamples.Competition.Permits
