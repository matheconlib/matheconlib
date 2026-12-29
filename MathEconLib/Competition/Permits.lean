/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module -- shake: keep-all

public import MathEconLib.Externalities.Permits

deprecated_module (since := "2026-12-07")

/-!
# Deprecated: moved to `MathEconLib.Externalities.Permits`

This path re-exports `MathEconLib.Externalities.Permits`. The declarations it introduced under
`MathEconLib.Competition.SupportingPrice` remain as deprecated aliases of the same names under
`MathEconLib.Externalities.SupportingPrice`. Structure-instance and anonymous-constructor notation
need the new structure name.
-/

public section

namespace MathEconLib.Competition.SupportingPrice

@[deprecated (since := "2026-12-07")] alias Problem.IsPermitEquilibrium :=
  Externalities.SupportingPrice.Problem.IsPermitEquilibrium
@[deprecated (since := "2026-12-07")] alias Problem.IsPermitEquilibrium.mk :=
  Externalities.SupportingPrice.Problem.IsPermitEquilibrium.mk
@[deprecated (since := "2026-12-07")] alias Problem.IsPermitEquilibrium.isPriceResponse :=
  Externalities.SupportingPrice.Problem.IsPermitEquilibrium.isPriceResponse
@[deprecated (since := "2026-12-07")] alias Problem.IsPermitEquilibrium.price_nonneg :=
  Externalities.SupportingPrice.Problem.IsPermitEquilibrium.price_nonneg
@[deprecated (since := "2026-12-07")] alias Problem.IsPermitEquilibrium.le_cap :=
  Externalities.SupportingPrice.Problem.IsPermitEquilibrium.le_cap
@[deprecated (since := "2026-12-07")] alias Problem.IsPermitEquilibrium.complementary_slackness :=
  Externalities.SupportingPrice.Problem.IsPermitEquilibrium.complementary_slackness
@[deprecated (since := "2026-12-07")] alias Problem.isPermitEquilibrium_iff :=
  Externalities.SupportingPrice.Problem.isPermitEquilibrium_iff
@[deprecated (since := "2026-12-07")]
alias Problem.IsPriceResponse.isPermitEquilibrium_at_aggregate :=
  Externalities.SupportingPrice.Problem.IsPriceResponse.isPermitEquilibrium_at_aggregate
@[deprecated (since := "2026-12-07")] alias Problem.IsPermitEquilibrium.mem_capFeasibleProfiles :=
  Externalities.SupportingPrice.Problem.IsPermitEquilibrium.mem_capFeasibleProfiles
@[deprecated (since := "2026-12-07")] alias Problem.IsPermitEquilibrium.isMaxOn_totalBenefit :=
  Externalities.SupportingPrice.Problem.IsPermitEquilibrium.isMaxOn_totalBenefit
@[deprecated (since := "2026-12-07")]
alias Problem.IsPermitEquilibrium.mem_capWelfareMaximizers_of_damage_const :=
  Externalities.SupportingPrice.Problem.IsPermitEquilibrium.mem_capWelfareMaximizers_of_damage_const

end MathEconLib.Competition.SupportingPrice

end
