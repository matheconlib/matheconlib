/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module -- shake: keep-all

public import MathEconLib.Externalities.SupportingPrice

deprecated_module (since := "2026-12-07")

/-!
# Deprecated: moved to `MathEconLib.Externalities.SupportingPrice`

This path re-exports `MathEconLib.Externalities.SupportingPrice`. The declarations it introduced
under `MathEconLib.Competition.SupportingPrice` remain as deprecated aliases of the same names under
`MathEconLib.Externalities.SupportingPrice`. Structure-instance and anonymous-constructor notation
need the new structure name.
-/

public section

namespace MathEconLib.Competition.SupportingPrice

@[deprecated (since := "2026-12-07")] alias SupportsOn := Externalities.SupportingPrice.SupportsOn
@[deprecated (since := "2026-12-07")] alias Problem := Externalities.SupportingPrice.Problem
@[deprecated (since := "2026-12-07")] alias Problem.mk := Externalities.SupportingPrice.Problem.mk
@[deprecated (since := "2026-12-07")] alias Problem.feasible :=
  Externalities.SupportingPrice.Problem.feasible
@[deprecated (since := "2026-12-07")] alias Problem.benefit :=
  Externalities.SupportingPrice.Problem.benefit
@[deprecated (since := "2026-12-07")] alias Problem.contribution :=
  Externalities.SupportingPrice.Problem.contribution
@[deprecated (since := "2026-12-07")] alias Problem.damage :=
  Externalities.SupportingPrice.Problem.damage
@[deprecated (since := "2026-12-07")] alias Problem.feasibleProfiles :=
  Externalities.SupportingPrice.Problem.feasibleProfiles
@[deprecated (since := "2026-12-07")] alias Problem.aggregate :=
  Externalities.SupportingPrice.Problem.aggregate
@[deprecated (since := "2026-12-07")] alias Problem.totalBenefit :=
  Externalities.SupportingPrice.Problem.totalBenefit
@[deprecated (since := "2026-12-07")] alias Problem.welfare :=
  Externalities.SupportingPrice.Problem.welfare
@[deprecated (since := "2026-12-07")] alias Problem.welfareMaximizers :=
  Externalities.SupportingPrice.Problem.welfareMaximizers
@[deprecated (since := "2026-12-07")] alias Problem.IsPriceResponse :=
  Externalities.SupportingPrice.Problem.IsPriceResponse
@[deprecated (since := "2026-12-07")] alias Problem.isPriceResponse_iff :=
  Externalities.SupportingPrice.Problem.isPriceResponse_iff
@[deprecated (since := "2026-12-07")] alias Problem.mem_welfareMaximizers_iff :=
  Externalities.SupportingPrice.Problem.mem_welfareMaximizers_iff
@[deprecated (since := "2026-12-07")] alias Problem.IsPriceResponse.mem_feasible :=
  Externalities.SupportingPrice.Problem.IsPriceResponse.mem_feasible
@[deprecated (since := "2026-12-07")] alias Problem.IsPriceResponse.isMaxOn :=
  Externalities.SupportingPrice.Problem.IsPriceResponse.isMaxOn
@[deprecated (since := "2026-12-07")] alias Problem.welfare_le_of_isPriceResponse :=
  Externalities.SupportingPrice.Problem.welfare_le_of_isPriceResponse
@[deprecated (since := "2026-12-07")] alias Problem.mem_welfareMaximizers_of_isPriceResponse :=
  Externalities.SupportingPrice.Problem.mem_welfareMaximizers_of_isPriceResponse

end MathEconLib.Competition.SupportingPrice

end
