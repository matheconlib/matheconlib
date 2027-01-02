/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.DynamicChoice.ConditionalSales
public import MathEconLibExamples.Econometrics.DynamicChoice.Deviation
public import MathEconLibExamples.Econometrics.DynamicChoice.History
public import MathEconLibExamples.Econometrics.DynamicChoice.TimedRepurchase
public import MathEconLibExamples.Econometrics.DynamicChoice.RandomUtility
public import MathEconLibExamples.Econometrics.DynamicChoice.StateReduction

/-!
# Dynamic choice and pricing at decision opportunities

The starting points are chapters 7, 8 and 12 in Tomasz Strzalecki (2025),
[*Stochastic Choice Theory*](https://doi.org/10.1017/9781009512749).
The modules cover finite history comparisons, continuation menus and the
conditional-independence reduction. They then apply this machinery to timing,
durable purchases and firm deviations.

* `Problem` and `ChoiceRule` separate the continuation from within-menu choice.
* `ShockModel.fixedEquiv` preserves all fixed points under state reduction.
* `TimedDemand.Primitives.same_candidates` compares two decision clocks.
* `Repurchase.fitted_fixed_iff` connects to the existing fitted-grid model.
* `Repurchase.mixedSales_iff` inverts sales conditional on consistent indices.
* `Demand.consistent_iff` substitutes solved demand into the firm's test.
* `Supply.deviationReturn_le` bounds returns to time-varying Markov deviations.

The worked examples and scope of each restriction are in
`docs/dynamic-choice/README.md`.
-/
