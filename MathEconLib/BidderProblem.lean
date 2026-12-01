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

`BidderProblem` describes one bidder on a bounded interval of values. A bid
determines a winning probability and an expected payment; the bidding strategy
maps values to bids. Composing with the strategy gives the interim winning
probability `q` and the bidder's utility `U` at the prescribed bid.

`HasUniversalIC` requires the prescribed bids to be feasible and optimal against
all feasible bids. This implies `HasTypeDeviationIC`, which compares only with
bids prescribed for other values in the interval. Type-deviation IC in turn
implies `HasEnvelopeIC`. Envelope IC gives monotonicity of `q` and the integral
representation of `U`. Type-deviation IC gives the payment identity and
determines the expected payment given the interim allocation and the utility
of the lowest type on the same value interval.

`toSingleParameterProblem` treats bids as real-valued actions, winning
probability as allocation, and expected payment as payment. The API carries the
type bounds, strategy, utility, and IC conditions across this conversion.
-/
