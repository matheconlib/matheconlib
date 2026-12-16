/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

import MathEconLib.Competition.Permits -- deprecated_module: ignore

/-!
# The deprecated path `MathEconLib.Competition.Permits`

A downstream-style module importing only the old path: the declarations that path provided
before the move are reachable through it, under their names in `MathEconLib.Externalities`.
-/

-- This module only contains `example`s, which are never public.
set_option linter.privateModule false

open MathEconLib.Externalities.SupportingPrice

example := @Problem.IsPermitEquilibrium
example := @Problem.IsPermitEquilibrium.mk
example := @Problem.IsPermitEquilibrium.isPriceResponse
example := @Problem.IsPermitEquilibrium.price_nonneg
example := @Problem.IsPermitEquilibrium.le_cap
example := @Problem.IsPermitEquilibrium.complementary_slackness
example := @Problem.isPermitEquilibrium_iff
example := @Problem.IsPriceResponse.isPermitEquilibrium_at_aggregate
example := @Problem.IsPermitEquilibrium.mem_capFeasibleProfiles
example := @Problem.IsPermitEquilibrium.isMaxOn_totalBenefit
example := @Problem.IsPermitEquilibrium.mem_capWelfareMaximizers_of_damage_const
