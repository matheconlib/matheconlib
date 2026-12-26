/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.RationalInattention.CaplinDean
public import MathEconLib.Choice.RationalInattention.Implications
public import MathEconLib.Choice.RationalInattention.Payoff
public import MathEconLib.Choice.RationalInattention.Population
public import MathEconLib.Choice.RationalInattention.Uniqueness

/-!
# Finite rational inattention

Import `MathEconLib.Choice.RationalInattention.Optimality` for the finite Shannon problem
or `MathEconLib.Choice.RationalInattention.CaplinDean` for a common unknown experiment cost.
This module also imports the link between them, the reduction to direct actions, uniqueness
conditions, the payoff error bound and population aggregation.

See `docs/RationalInattention.md` for the formulas, examples, and scope of the results.
-/
