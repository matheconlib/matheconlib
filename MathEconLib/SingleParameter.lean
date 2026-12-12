/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module  -- shake: keep-all

public import MathEconLib.SingleParameter.Basic
public import MathEconLib.SingleParameter.Choice
public import MathEconLib.SingleParameter.EnvelopeIC
public import MathEconLib.SingleParameter.IC
public import MathEconLib.SingleParameter.Payment
public import MathEconLib.SingleParameter.PostedPrice
public import MathEconLib.SingleParameter.Revelation

/-!
# Single-parameter choice

This module collects the deterministic single-parameter development.
`SingleParameterProblem` describes a choice problem for an agent whose private type is a real
number in the closed interval `[lowestType, highestType]`. The agent chooses an action of an
arbitrary type `Action`; each action determines an allocation in `[0, 1]` and a payment, and the
`strategy` field records the action selected by each type. The agent's payoff is quasilinear,
`v * allocation a - payment a`.

`SingleParameterProblem.HasEnvelopeIC`, `SingleParameterProblem.HasTypeDeviationIC`, and
`SingleParameterProblem.HasUniversalIC` define three levels of incentive compatibility, from
weakest to strongest. `SingleParameterProblem.IsIndividuallyRational` records participation
separately. Under envelope IC, `SingleParameterProblem.q_monotoneOn` gives monotonicity of the
induced allocation, and `SingleParameterProblem.integral_rep` writes utility as its value at the
lowest type plus the integral of the induced allocation. `SingleParameterProblem.payment_identity`
and `SingleParameterProblem.payment_unique` determine the payment made along the strategy, and
`SingleParameterProblem.typeDeviationIC_of_monotone_q` gives the converse. The single-agent
revelation principle is `SingleParameterProblem.revelation_principle`: every type-deviation IC
problem is implemented by its reduced form, in which truthful reporting is incentive compatible.

`SingleParameterProblem.postedPriceProblem`, a buyer facing a fixed posted price who decides
whether to buy, is a worked application.
-/
