/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.QuantalPricing.Convergence
public import MathEconLibExamples.Econometrics.QuantalPricing.MarketExample
public import MathEconLibExamples.Econometrics.QuantalPricing.MergerComparison
public import MathEconLibExamples.Econometrics.QuantalPricing.Recovery
public import MathEconLibExamples.Econometrics.QuantalPricing.Recursive
public import MathEconLibExamples.Econometrics.QuantalPricing.RobustWelfare

/-!
# Alternative pricing rules for the same mixed-logit demand

The supply interface accepts finite portfolio menus. It supports pure Bertrand
pricing, mixed Nash, and entropy-regularized logit quantal response equilibrium.
The game, identification and analytical solution lemmas can be imported separately.

See `docs/automobile-blp/QuantalPricing.md` for the model and
`docs/automobile-blp/MergerWelfare.md` for the conditions under which
more precise pricing after a merger benefits consumers.
-/
