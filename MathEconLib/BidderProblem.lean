/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module  -- shake: keep-all

public import MathEconLib.BidderProblem.Basic
public import MathEconLib.BidderProblem.EnvelopeIC
public import MathEconLib.BidderProblem.TypeDeviationIC
public import MathEconLib.BidderProblem.UniversalIC

/-!
# The interim bidder problem

`MathEconLib.BidderProblem` describes one bidder with values in the closed
interval from `lowestType` to `highestType`. For a bid, `winProb` gives the
interim winning probability and `cost` gives the interim expected cost.
`strategy` maps types to bids. The induced winning probability `q` is
`winProb ∘ strategy`, and `U` is the bidder's payoff at the prescribed bid.

`MathEconLib.BidderProblem.HasUniversalIC` requires each type in the interval
to have a prescribed bid in the supplied set `S` and weakly prefer that bid
to every bid in `S`. It implies `MathEconLib.BidderProblem.HasTypeDeviationIC`,
which compares the prescribed bid with those for types in the interval.
Type-deviation IC implies `MathEconLib.BidderProblem.HasEnvelopeIC`, which
gives monotonicity of `q` and an integral representation of `U` on the type
interval. Type-deviation IC gives a payment identity on that interval. Two
type-deviation IC problems with matching endpoints, equal `q` as functions,
and the same lowest-type utility have equal `cost ∘ strategy` on the interval.

`MathEconLib.BidderProblem.toSingleParameterProblem` uses real-valued bids as
actions, `winProb` as allocation, and `cost` as payment.
-/
