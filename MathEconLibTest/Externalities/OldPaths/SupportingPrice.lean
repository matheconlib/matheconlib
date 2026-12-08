/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

import MathEconLib.Competition.SupportingPrice -- deprecated_module: ignore

/-!
# The deprecated path `MathEconLib.Competition.SupportingPrice`

A downstream-style module importing only the old path: the declarations that path provided
before the move are reachable through it, under their names in `MathEconLib.Externalities`.
-/

-- This module only contains `example`s, which are never public.
set_option linter.privateModule false

open MathEconLib.Externalities.SupportingPrice

example := @SupportsOn
example := @Problem
example := @Problem.mk
example := @Problem.feasible
example := @Problem.benefit
example := @Problem.contribution
example := @Problem.damage
example := @Problem.feasibleProfiles
example := @Problem.aggregate
example := @Problem.totalBenefit
example := @Problem.welfare
example := @Problem.welfareMaximizers
example := @Problem.IsPriceResponse
example := @Problem.isPriceResponse_iff
example := @Problem.mem_welfareMaximizers_iff
example := @Problem.IsPriceResponse.mem_feasible
example := @Problem.IsPriceResponse.isMaxOn
example := @Problem.welfare_le_of_isPriceResponse
example := @Problem.mem_welfareMaximizers_of_isPriceResponse
