/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

import MathEconLib.Competition.JointCaps -- deprecated_module: ignore

/-!
# The deprecated path `MathEconLib.Competition.JointCaps`

A downstream-style module importing only the old path: the declarations that path provided
before the move are reachable through it, under their names in `MathEconLib.Externalities`.
-/

-- This module only contains `example`s, which are never public.
set_option linter.privateModule false

open MathEconLib.Externalities.SupportingPrice

example := @Problem.jointlyFeasibleProfiles
example := @Problem.jointWelfareMaximizers
example := @Problem.mem_jointlyFeasibleProfiles_iff
example := @Problem.mem_jointWelfareMaximizers_iff
example := @Problem.mem_jointWelfareMaximizers_of_isPriceResponse
