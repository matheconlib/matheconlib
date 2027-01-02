/-
Copyright (c) 2026 Feng Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Feng Lin
-/
module

public import MathEconLib.Demand.CES.Basic
public import MathEconLib.Demand.CES.Cost
public import MathEconLib.Demand.CES.Finite

/-!
# CES demand and the price index

One development serves households and firms, for a measure of goods and any elasticity of
substitution `σ > 0` with `σ ≠ 1`. Start from `mem_maximizers_cesAggregator_iff_ae_eq_cesDemand` for
demand and `isLeast_cost_cesAggregator` for the price index as the least cost of one unit. With
finitely many goods and `σ > 1`, `maximizers_cesSum_finite` uses ordinary sums.
-/
