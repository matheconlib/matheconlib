/-
Copyright (c) 2026 Ruiz Chen, Scott Duke Kominers, Daniel Lyng, Jujian Zhang,
Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ruiz Chen, Scott Duke Kominers, Daniel Lyng, Jujian Zhang, Bo Cowgill
-/
module

public import MathEconLib.Mechanism.Auctions.AllPurchase.Spec
public import MathEconLib.Mechanism.Auctions.FirstAndSecondPay
public import MathEconLib.Mechanism.Choice
public import MathEconLib.Mechanism.Core.Bayesian
public import MathEconLib.Mechanism.Core.BayesianIC
public import MathEconLib.Mechanism.Core.BayesianUtility
public import MathEconLib.Mechanism.Core.DeterministicIC
public import MathEconLib.Mechanism.Core.DeterministicICCompatibility
public import MathEconLib.Mechanism.Core.SolutionConcepts
public import MathEconLib.Mechanism.Core.Strategic
public import MathEconLib.Mechanism.Core.Utility
public import MathEconLib.Mechanism.Core.UtilityCompatibility
public import MathEconLib.Mechanism.CyclicMonotonicity
public import MathEconLib.Mechanism.CyclicMonotonicity.Uniqueness
public import MathEconLib.Mechanism.FullSurplusExtraction
public import MathEconLib.Mechanism.Groves

/-!
# Mechanisms, incentives, and induced games

Mechanisms assign outcomes and signed monetary transfers to action profiles without specifying
preferences. Deterministic incentive compatibility can use explicit comparisons of complete
consequences: physical outcomes and signed transfer vectors, evaluated at fixed true type profiles.
`Mechanism.IsDSICWith` requires dominant intended actions; `Mechanism.IsExPostICWith` requires
intended play to be Nash. These comparison predicates require neither a numerical utility
representation nor quasilinearity.

Quasilinear environments evaluate outcomes at true type profiles and add signed transfers to
outcome values. The retained quasilinear incentive, participation and total-value efficiency APIs
use this evaluator. Budget balance and revenue accounting depend only on transfers. All-purchase
specifications describe allocation and payment rules for auctions in which every agent pays.

Direct mechanisms induce strategic games in which dominant-strategy incentive compatibility is
equivalent to dominance of truthful reporting. Mechanisms also induce Bayesian games whose payoffs
evaluate the same utility at the realized true type profile. Fixing those types recovers the
strategic utility game. Action translation commutes with both induced-game constructions.
Quasilinear conditional Bayesian IC permits correlated types, interdependent values and
multidimensional type spaces. Its full-space pointwise version implies truthful Bayesian Nash
equilibrium under the stated analytic hypotheses.

## Main definitions

* `Mechanism`: Outcome and signed-transfer rules for dependent action profiles.
* `Mechanism.IsDSICWith`: Dominant intended actions under explicit consequence comparisons.
* `Mechanism.IsExPostICWith`: Ex-post Nash intended play under explicit consequence comparisons.
* `QuasilinearEnvironment`: Values at true type profiles and quasilinear utility.
* `DirectMechanism.IsDSIC`: Quasilinear dominant-strategy IC without a type prior.
* `DirectMechanism.IsTotalValueMaximizingOn`: At each truthful profile, the selected outcome
  belongs to a fixed feasible set and maximizes total value there.
* `DirectMechanism.Quasilinear.IsBICOn`: Quasilinear conditional Bayesian IC on declared type/report
  sets.
* `QuasilinearEnvironment.utilityGame`: The strategic game induced at a fixed true type profile.
* `Mechanism.inducedBayesianGame`: The Bayesian game with the mechanism's quasilinear utility.
* `AllPurchaseSpec`: Allocation and payment requirements for an all-purchase auction.

## Main statements

* `DirectMechanism.isDSIC_iff_isDominant`: Truthful dominance characterizes incentive compatibility.
* `DirectMechanism.Quasilinear.isDSIC_groves`: An efficient Groves rule with private values and an
  own-report-invariant offset is dominant-strategy incentive compatible.
* `DirectMechanism.Quasilinear.isDSIC_clarkePivot`: Attained opponents' welfare gives the offset.
* `DirectMechanism.IsDSIC.isNash`: Incentive compatibility gives a truthful Nash equilibrium.
* `DirectMechanism.Quasilinear.IsBIC.isBNE`: Full-space pointwise BIC gives a truthful Bayesian
  equilibrium.
* `Mechanism.inducedBayesianGame_comap`: Translating mechanism actions translates its Bayesian game.
* `DirectMechanism.Quasilinear.exists_isDSIC_iff_sliceCyclicallyMonotone`: Rochet's theorem:
  under private values, DSIC transfers exist exactly when every agent's slice is cyclically
  monotone.
* `DirectMechanism.Quasilinear.existsUnique_transfer_iff`: For a slice-cyclically monotone rule
  under private values, DSIC transfers with zero payment at an anchor report are unique exactly when
  the path potentials from the anchor to each report and back sum to zero on every slice.
* `DirectMechanism.Quasilinear.exists_fullSurplusExtraction`: Crémer–McLean: with a finite
  prior with positive marginals and convexly independent rows, an efficient rule on a feasible
  set has BIC transfers that leave every type zero interim utility and extract the full expected
  surplus.

First-and-second-pay auctions are specified and implemented in
`MathEconLib.Mechanism.Auctions.FirstAndSecondPay`.

## Tags

mechanism design, quasilinear utility, incentive compatibility, dominant strategies, strategic
games, bayesian games, all-purchase auctions
-/
