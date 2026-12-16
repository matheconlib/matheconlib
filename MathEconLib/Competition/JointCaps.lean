/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module -- shake: keep-all

public import MathEconLib.Externalities.JointCaps

deprecated_module (since := "2026-12-07")

/-!
# Deprecated: moved to `MathEconLib.Externalities.JointCaps`

This path re-exports `MathEconLib.Externalities.JointCaps`. The declarations it introduced under
`MathEconLib.Competition.SupportingPrice` remain as deprecated aliases of the same names under
`MathEconLib.Externalities.SupportingPrice`. Structure-instance and anonymous-constructor notation
need the new structure name.
-/

public section

namespace MathEconLib.Competition.SupportingPrice

@[deprecated (since := "2026-12-07")] alias Problem.jointlyFeasibleProfiles :=
  Externalities.SupportingPrice.Problem.jointlyFeasibleProfiles
@[deprecated (since := "2026-12-07")] alias Problem.jointWelfareMaximizers :=
  Externalities.SupportingPrice.Problem.jointWelfareMaximizers
@[deprecated (since := "2026-12-07")] alias Problem.mem_jointlyFeasibleProfiles_iff :=
  Externalities.SupportingPrice.Problem.mem_jointlyFeasibleProfiles_iff
@[deprecated (since := "2026-12-07")] alias Problem.mem_jointWelfareMaximizers_iff :=
  Externalities.SupportingPrice.Problem.mem_jointWelfareMaximizers_iff
@[deprecated (since := "2026-12-07")] alias Problem.mem_jointWelfareMaximizers_of_isPriceResponse :=
  Externalities.SupportingPrice.Problem.mem_jointWelfareMaximizers_of_isPriceResponse

end MathEconLib.Competition.SupportingPrice

end
