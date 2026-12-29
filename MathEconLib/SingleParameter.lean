/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module  -- shake: keep-all

public import MathEconLib.Pricing.SingleParameter.Basic
public import MathEconLib.Pricing.SingleParameter.Choice
public import MathEconLib.Pricing.SingleParameter.EnvelopeIC
public import MathEconLib.Pricing.SingleParameter.IC
public import MathEconLib.Pricing.SingleParameter.Payment
public import MathEconLib.Pricing.SingleParameter.PostedPrice
public import MathEconLib.Pricing.SingleParameter.Revelation

/-!
# Single-parameter choice

This module collects the deterministic single-parameter development.
`SingleParameterProblem` describes a choice problem for an agent whose private type is a real
number in the closed interval `[lowestType, highestType]`. The agent chooses an action of an
arbitrary type `Action`; each action determines an allocation in `[0, 1]` and a payment, and the
`strategy` field records the action selected by each type. The agent's payoff is quasilinear,
`v * allocation a - payment a`.

`SingleParameterProblem.HasEnvelopeIC` states the envelope inequality.
`SingleParameterProblem.HasTypeDeviationIC` checks deviations to the actions assigned to other
types in the interval. `SingleParameterProblem.HasUniversalIC` requires each type in the interval
to choose an action in the feasible set `S` and weakly prefer it to every action in `S`.
`SingleParameterProblem.IsIndividuallyRational` records participation
separately. Under envelope IC, `SingleParameterProblem.q_monotoneOn` gives monotonicity of the
induced allocation, and `SingleParameterProblem.integral_rep` writes utility as its value at the
lowest type plus the integral of the induced allocation.
`SingleParameterProblem.payment_identity` gives the payment along the
strategy under envelope IC. `SingleParameterProblem.payment_unique` gives equal payments for two
envelope-IC problems with the same type interval, induced allocation, and lowest-type utility.
`SingleParameterProblem.typeDeviationIC_of_monotone_q` gives type-deviation IC when the induced
allocation is monotone on the type interval and payments along the strategy satisfy the canonical
integral payment identity. The single-agent
revelation principle is `SingleParameterProblem.revelation_principle`: every type-deviation IC
problem is implemented by its reduced form, in which truthful reporting is incentive compatible over
reports in the type interval.

`SingleParameterProblem.postedPriceProblem`, a buyer facing a fixed posted price who decides
whether to buy, is a worked application.
-/

module

public import MathEconLib.Pricing.SingleParameter

/-! Compatibility import for `MathEconLib.Pricing.SingleParameter`. -/
