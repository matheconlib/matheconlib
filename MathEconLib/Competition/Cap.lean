/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module -- shake: keep-all

public import MathEconLib.Externalities.Cap

deprecated_module (since := "2026-12-07")

/-!
# Deprecated: moved to `MathEconLib.Externalities.Cap`

This path re-exports `MathEconLib.Externalities.Cap`. The declarations it introduced under
`MathEconLib.Competition.SupportingPrice` remain as deprecated aliases of the same names under
`MathEconLib.Externalities.SupportingPrice`. Structure-instance and anonymous-constructor notation
need the new structure name.
-/

public section

namespace MathEconLib.Competition.SupportingPrice

@[deprecated (since := "2026-12-07")] alias Problem.capFeasibleProfiles :=
  Externalities.SupportingPrice.Problem.capFeasibleProfiles
@[deprecated (since := "2026-12-07")] alias Problem.capWelfareMaximizers :=
  Externalities.SupportingPrice.Problem.capWelfareMaximizers
@[deprecated (since := "2026-12-07")] alias Problem.mem_capFeasibleProfiles_iff :=
  Externalities.SupportingPrice.Problem.mem_capFeasibleProfiles_iff
@[deprecated (since := "2026-12-07")] alias Problem.jointlyFeasibleProfiles_unit :=
  Externalities.SupportingPrice.Problem.jointlyFeasibleProfiles_unit
@[deprecated (since := "2026-12-07")] alias Problem.mem_capWelfareMaximizers_iff :=
  Externalities.SupportingPrice.Problem.mem_capWelfareMaximizers_iff
@[deprecated (since := "2026-12-07")] alias Problem.mem_capWelfareMaximizers_of_isPriceResponse :=
  Externalities.SupportingPrice.Problem.mem_capWelfareMaximizers_of_isPriceResponse

end MathEconLib.Competition.SupportingPrice

end
