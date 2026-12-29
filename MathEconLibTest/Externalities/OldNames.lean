/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

import MathEconLib.Competition.SupportingPrice -- deprecated_module: ignore
import MathEconLib.Competition.Cap -- deprecated_module: ignore
import MathEconLib.Competition.JointCaps -- deprecated_module: ignore
import MathEconLib.Competition.Permits -- deprecated_module: ignore
import MathEconLib.Competition.Pigou -- deprecated_module: ignore

/-!
# Deprecated names under `MathEconLib.Competition`

Each declaration the old externality modules introduced under `MathEconLib.Competition` is a
deprecated alias of the same name under `MathEconLib.Externalities`, available from the old import
paths.
-/

-- This module only contains `example`s, which are never public.
set_option linter.privateModule false
-- The aliases checked here are deprecated on purpose.
set_option linter.deprecated false

open MathEconLib

/-! ### `MathEconLib.Competition.SupportingPrice` -/

example : @Competition.SupportingPrice.SupportsOn = @Externalities.SupportingPrice.SupportsOn := rfl
example : @Competition.SupportingPrice.Problem = @Externalities.SupportingPrice.Problem := rfl
example : @Competition.SupportingPrice.Problem.mk = @Externalities.SupportingPrice.Problem.mk := rfl
example : @Competition.SupportingPrice.Problem.feasible =
    @Externalities.SupportingPrice.Problem.feasible := rfl
example : @Competition.SupportingPrice.Problem.benefit =
    @Externalities.SupportingPrice.Problem.benefit := rfl
example : @Competition.SupportingPrice.Problem.contribution =
    @Externalities.SupportingPrice.Problem.contribution := rfl
example : @Competition.SupportingPrice.Problem.damage =
    @Externalities.SupportingPrice.Problem.damage := rfl
example : @Competition.SupportingPrice.Problem.feasibleProfiles =
    @Externalities.SupportingPrice.Problem.feasibleProfiles := rfl
example : @Competition.SupportingPrice.Problem.aggregate =
    @Externalities.SupportingPrice.Problem.aggregate := rfl
example : @Competition.SupportingPrice.Problem.totalBenefit =
    @Externalities.SupportingPrice.Problem.totalBenefit := rfl
example : @Competition.SupportingPrice.Problem.welfare =
    @Externalities.SupportingPrice.Problem.welfare := rfl
example : @Competition.SupportingPrice.Problem.welfareMaximizers =
    @Externalities.SupportingPrice.Problem.welfareMaximizers := rfl
example : @Competition.SupportingPrice.Problem.IsPriceResponse =
    @Externalities.SupportingPrice.Problem.IsPriceResponse := rfl
example : @Competition.SupportingPrice.Problem.isPriceResponse_iff =
    @Externalities.SupportingPrice.Problem.isPriceResponse_iff := rfl
example : @Competition.SupportingPrice.Problem.mem_welfareMaximizers_iff =
    @Externalities.SupportingPrice.Problem.mem_welfareMaximizers_iff := rfl
example : @Competition.SupportingPrice.Problem.IsPriceResponse.mem_feasible =
    @Externalities.SupportingPrice.Problem.IsPriceResponse.mem_feasible := rfl
example : @Competition.SupportingPrice.Problem.IsPriceResponse.isMaxOn =
    @Externalities.SupportingPrice.Problem.IsPriceResponse.isMaxOn := rfl
example : @Competition.SupportingPrice.Problem.welfare_le_of_isPriceResponse =
    @Externalities.SupportingPrice.Problem.welfare_le_of_isPriceResponse := rfl
example : @Competition.SupportingPrice.Problem.mem_welfareMaximizers_of_isPriceResponse =
    @Externalities.SupportingPrice.Problem.mem_welfareMaximizers_of_isPriceResponse := rfl

/-! ### `MathEconLib.Competition.Cap` -/

example : @Competition.SupportingPrice.Problem.capFeasibleProfiles =
    @Externalities.SupportingPrice.Problem.capFeasibleProfiles := rfl
example : @Competition.SupportingPrice.Problem.capWelfareMaximizers =
    @Externalities.SupportingPrice.Problem.capWelfareMaximizers := rfl
example : @Competition.SupportingPrice.Problem.mem_capFeasibleProfiles_iff =
    @Externalities.SupportingPrice.Problem.mem_capFeasibleProfiles_iff := rfl
example : @Competition.SupportingPrice.Problem.jointlyFeasibleProfiles_unit =
    @Externalities.SupportingPrice.Problem.jointlyFeasibleProfiles_unit := rfl
example : @Competition.SupportingPrice.Problem.mem_capWelfareMaximizers_iff =
    @Externalities.SupportingPrice.Problem.mem_capWelfareMaximizers_iff := rfl
example : @Competition.SupportingPrice.Problem.mem_capWelfareMaximizers_of_isPriceResponse =
    @Externalities.SupportingPrice.Problem.mem_capWelfareMaximizers_of_isPriceResponse := rfl

/-! ### `MathEconLib.Competition.JointCaps` -/

example : @Competition.SupportingPrice.Problem.jointlyFeasibleProfiles =
    @Externalities.SupportingPrice.Problem.jointlyFeasibleProfiles := rfl
example : @Competition.SupportingPrice.Problem.jointWelfareMaximizers =
    @Externalities.SupportingPrice.Problem.jointWelfareMaximizers := rfl
example : @Competition.SupportingPrice.Problem.mem_jointlyFeasibleProfiles_iff =
    @Externalities.SupportingPrice.Problem.mem_jointlyFeasibleProfiles_iff := rfl
example : @Competition.SupportingPrice.Problem.mem_jointWelfareMaximizers_iff =
    @Externalities.SupportingPrice.Problem.mem_jointWelfareMaximizers_iff := rfl
example : @Competition.SupportingPrice.Problem.mem_jointWelfareMaximizers_of_isPriceResponse =
    @Externalities.SupportingPrice.Problem.mem_jointWelfareMaximizers_of_isPriceResponse := rfl

/-! ### `MathEconLib.Competition.Permits` -/

example : @Competition.SupportingPrice.Problem.IsPermitEquilibrium =
    @Externalities.SupportingPrice.Problem.IsPermitEquilibrium := rfl
example : @Competition.SupportingPrice.Problem.IsPermitEquilibrium.mk =
    @Externalities.SupportingPrice.Problem.IsPermitEquilibrium.mk := rfl
example : @Competition.SupportingPrice.Problem.IsPermitEquilibrium.isPriceResponse =
    @Externalities.SupportingPrice.Problem.IsPermitEquilibrium.isPriceResponse := rfl
example : @Competition.SupportingPrice.Problem.IsPermitEquilibrium.price_nonneg =
    @Externalities.SupportingPrice.Problem.IsPermitEquilibrium.price_nonneg := rfl
example : @Competition.SupportingPrice.Problem.IsPermitEquilibrium.le_cap =
    @Externalities.SupportingPrice.Problem.IsPermitEquilibrium.le_cap := rfl
example : @Competition.SupportingPrice.Problem.IsPermitEquilibrium.complementary_slackness =
    @Externalities.SupportingPrice.Problem.IsPermitEquilibrium.complementary_slackness := rfl
example : @Competition.SupportingPrice.Problem.isPermitEquilibrium_iff =
    @Externalities.SupportingPrice.Problem.isPermitEquilibrium_iff := rfl
example : @Competition.SupportingPrice.Problem.IsPriceResponse.isPermitEquilibrium_at_aggregate =
    @Externalities.SupportingPrice.Problem.IsPriceResponse.isPermitEquilibrium_at_aggregate := rfl
example : @Competition.SupportingPrice.Problem.IsPermitEquilibrium.mem_capFeasibleProfiles =
    @Externalities.SupportingPrice.Problem.IsPermitEquilibrium.mem_capFeasibleProfiles := rfl
example : @Competition.SupportingPrice.Problem.IsPermitEquilibrium.isMaxOn_totalBenefit =
    @Externalities.SupportingPrice.Problem.IsPermitEquilibrium.isMaxOn_totalBenefit := rfl
open Competition.SupportingPrice.Problem.IsPermitEquilibrium in
open Externalities.SupportingPrice.Problem in
example : @mem_capWelfareMaximizers_of_damage_const =
    @IsPermitEquilibrium.mem_capWelfareMaximizers_of_damage_const := rfl

/-! ### `MathEconLib.Competition.Pigou` -/

example : @Competition.Pigou.Problem = @Externalities.Pigou.Problem := rfl
example : @Competition.Pigou.Problem.mk = @Externalities.Pigou.Problem.mk := rfl
example : @Competition.Pigou.Problem.benefit = @Externalities.Pigou.Problem.benefit := rfl
example : @Competition.Pigou.Problem.damage = @Externalities.Pigou.Problem.damage := rfl
example : @Competition.Pigou.feasibleProfiles = @Externalities.Pigou.feasibleProfiles := rfl
example : @Competition.Pigou.charge = @Externalities.Pigou.charge := rfl
example : @Competition.Pigou.charge_apply = @Externalities.Pigou.charge_apply := rfl
example : @Competition.Pigou.Problem.toProblem = @Externalities.Pigou.Problem.toProblem := rfl
example : @Competition.Pigou.Problem.welfare = @Externalities.Pigou.Problem.welfare := rfl
example : @Competition.Pigou.Problem.IsTaxResponse =
    @Externalities.Pigou.Problem.IsTaxResponse := rfl
example : @Competition.Pigou.Problem.welfareMaximizers =
    @Externalities.Pigou.Problem.welfareMaximizers := rfl
example : @Competition.Pigou.Problem.SupportsDamageAt =
    @Externalities.Pigou.Problem.SupportsDamageAt := rfl
example : @Competition.Pigou.Problem.isTaxResponse_iff =
    @Externalities.Pigou.Problem.isTaxResponse_iff := rfl
example : @Competition.Pigou.Problem.mem_welfareMaximizers_iff =
    @Externalities.Pigou.Problem.mem_welfareMaximizers_iff := rfl
example : @Competition.Pigou.Problem.supportsDamageAt_iff =
    @Externalities.Pigou.Problem.supportsDamageAt_iff := rfl
example : @Competition.Pigou.Problem.IsTaxResponse.mem_feasible =
    @Externalities.Pigou.Problem.IsTaxResponse.mem_feasible := rfl
example : @Competition.Pigou.Problem.IsTaxResponse.isMaxOn =
    @Externalities.Pigou.Problem.IsTaxResponse.isMaxOn := rfl
example : @Competition.Pigou.Problem.mem_welfareMaximizers_of_isTaxResponse =
    @Externalities.Pigou.Problem.mem_welfareMaximizers_of_isTaxResponse := rfl
example : @Competition.Pigou.Problem.supportsDamageAt_of_hasDerivWithinAt =
    @Externalities.Pigou.Problem.supportsDamageAt_of_hasDerivWithinAt := rfl
example : @Competition.Pigou.Problem.mem_welfareMaximizers_of_pigou =
    @Externalities.Pigou.Problem.mem_welfareMaximizers_of_pigou := rfl
example : @Competition.Pigou.Problem.isTaxResponse_of_mem_welfareMaximizers =
    @Externalities.Pigou.Problem.isTaxResponse_of_mem_welfareMaximizers := rfl
example : @Competition.Pigou.Problem.isTaxResponse_derivWithin_iff =
    @Externalities.Pigou.Problem.isTaxResponse_derivWithin_iff := rfl
