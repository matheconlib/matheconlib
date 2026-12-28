/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module -- shake: keep-all

public import MathEconLib.Externalities.Pigou

deprecated_module (since := "2026-12-07")

/-!
# Deprecated: moved to `MathEconLib.Externalities.Pigou`

This path re-exports `MathEconLib.Externalities.Pigou`. The declarations it introduced under
`MathEconLib.Competition.Pigou` remain as deprecated aliases of the same names under
`MathEconLib.Externalities.Pigou`. Structure-instance and anonymous-constructor notation need the
new structure name.
-/

public section

namespace MathEconLib.Competition.Pigou

@[deprecated (since := "2026-12-07")] alias Problem := Externalities.Pigou.Problem
@[deprecated (since := "2026-12-07")] alias Problem.mk := Externalities.Pigou.Problem.mk
@[deprecated (since := "2026-12-07")] alias Problem.benefit := Externalities.Pigou.Problem.benefit
@[deprecated (since := "2026-12-07")] alias Problem.damage := Externalities.Pigou.Problem.damage
@[deprecated (since := "2026-12-07")] alias feasibleProfiles := Externalities.Pigou.feasibleProfiles
@[deprecated (since := "2026-12-07")] alias charge := Externalities.Pigou.charge
@[deprecated (since := "2026-12-07")] alias charge_apply := Externalities.Pigou.charge_apply
@[deprecated (since := "2026-12-07")] alias Problem.toProblem :=
  Externalities.Pigou.Problem.toProblem
@[deprecated (since := "2026-12-07")] alias Problem.welfare := Externalities.Pigou.Problem.welfare
@[deprecated (since := "2026-12-07")] alias Problem.IsTaxResponse :=
  Externalities.Pigou.Problem.IsTaxResponse
@[deprecated (since := "2026-12-07")] alias Problem.welfareMaximizers :=
  Externalities.Pigou.Problem.welfareMaximizers
@[deprecated (since := "2026-12-07")] alias Problem.SupportsDamageAt :=
  Externalities.Pigou.Problem.SupportsDamageAt
@[deprecated (since := "2026-12-07")] alias Problem.isTaxResponse_iff :=
  Externalities.Pigou.Problem.isTaxResponse_iff
@[deprecated (since := "2026-12-07")] alias Problem.mem_welfareMaximizers_iff :=
  Externalities.Pigou.Problem.mem_welfareMaximizers_iff
@[deprecated (since := "2026-12-07")] alias Problem.supportsDamageAt_iff :=
  Externalities.Pigou.Problem.supportsDamageAt_iff
@[deprecated (since := "2026-12-07")] alias Problem.IsTaxResponse.mem_feasible :=
  Externalities.Pigou.Problem.IsTaxResponse.mem_feasible
@[deprecated (since := "2026-12-07")] alias Problem.IsTaxResponse.isMaxOn :=
  Externalities.Pigou.Problem.IsTaxResponse.isMaxOn
@[deprecated (since := "2026-12-07")] alias Problem.mem_welfareMaximizers_of_isTaxResponse :=
  Externalities.Pigou.Problem.mem_welfareMaximizers_of_isTaxResponse
@[deprecated (since := "2026-12-07")] alias Problem.supportsDamageAt_of_hasDerivWithinAt :=
  Externalities.Pigou.Problem.supportsDamageAt_of_hasDerivWithinAt
@[deprecated (since := "2026-12-07")] alias Problem.mem_welfareMaximizers_of_pigou :=
  Externalities.Pigou.Problem.mem_welfareMaximizers_of_pigou
@[deprecated (since := "2026-12-07")] alias Problem.isTaxResponse_of_mem_welfareMaximizers :=
  Externalities.Pigou.Problem.isTaxResponse_of_mem_welfareMaximizers
@[deprecated (since := "2026-12-07")] alias Problem.isTaxResponse_derivWithin_iff :=
  Externalities.Pigou.Problem.isTaxResponse_derivWithin_iff

end MathEconLib.Competition.Pigou

end
