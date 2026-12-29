/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

import MathEconLib.Competition.Pigou -- deprecated_module: ignore

/-!
# The deprecated path `MathEconLib.Competition.Pigou`

A downstream-style module importing only the old path: the declarations that path provided
before the move are reachable through it, under their names in `MathEconLib.Externalities`.
-/

-- This module only contains `example`s, which are never public.
set_option linter.privateModule false

open MathEconLib.Externalities.Pigou

example := @Problem
example := @Problem.mk
example := @Problem.benefit
example := @Problem.damage
example := @feasibleProfiles
example := @charge
example := @charge_apply
example := @Problem.toProblem
example := @Problem.welfare
example := @Problem.IsTaxResponse
example := @Problem.welfareMaximizers
example := @Problem.SupportsDamageAt
example := @Problem.isTaxResponse_iff
example := @Problem.mem_welfareMaximizers_iff
example := @Problem.supportsDamageAt_iff
example := @Problem.IsTaxResponse.mem_feasible
example := @Problem.IsTaxResponse.isMaxOn
example := @Problem.mem_welfareMaximizers_of_isTaxResponse
example := @Problem.supportsDamageAt_of_hasDerivWithinAt
example := @Problem.mem_welfareMaximizers_of_pigou
example := @Problem.isTaxResponse_of_mem_welfareMaximizers
example := @Problem.isTaxResponse_derivWithin_iff
