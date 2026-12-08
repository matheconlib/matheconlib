/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

import MathEconLib.Competition.Cap -- deprecated_module: ignore

/-!
# The deprecated path `MathEconLib.Competition.Cap`

A downstream-style module importing only the old path: the declarations that path provided
before the move are reachable through it, under their names in `MathEconLib.Externalities`.
-/

-- This module only contains `example`s, which are never public.
set_option linter.privateModule false

open MathEconLib.Externalities.SupportingPrice

example := @Problem.capFeasibleProfiles
example := @Problem.capWelfareMaximizers
example := @Problem.mem_capFeasibleProfiles_iff
example := @Problem.jointlyFeasibleProfiles_unit
example := @Problem.mem_capWelfareMaximizers_iff
example := @Problem.mem_capWelfareMaximizers_of_isPriceResponse
