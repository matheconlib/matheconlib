/-
Copyright (c) 2026 Ritik Jain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ritik Jain
-/
module

public import MathEconLib.SocialChoice.Arrow
public import MathEconLib.SocialChoice.ArrowBoundary
public import MathEconLib.SocialChoice.ArrowDispatch
public import MathEconLib.SocialChoice.ArrowLimitedConsideration
public import MathEconLib.SocialChoice.Basic
public import MathEconLib.SocialChoice.Defs
public import MathEconLib.SocialChoice.Dictatorship
public import MathEconLib.SocialChoice.LimitedConsideration
public import MathEconLib.SocialChoice.Majority
public import MathEconLib.SocialChoice.May

/-!
# Social choice

This module collects MathEconLib's social choice layer: social welfare functions on a domain of
preference profiles, their axioms, majority rule, and the theorems of Arrow and May.
The Arrow interface supports strict, complete and mixed individual rankings. Society's
preference may have ties.

## Main topics

* Social welfare functions: `SocialWelfareFunction D`, a complete preference of society at each
  profile in `D`, with the Pareto, IIA, anonymity, neutrality and positive responsiveness axioms.
* `arrow` selects the conclusion from explicit hypotheses, including the nonimposition
  alternative, serial priority and the finite winning split criterion on infinite electorates.
* `decisiveUltrafilter` records which coalitions can enforce their strict comparisons.
  `ultrafilterRule` constructs an aggregation rule from any ultrafilter.
* Limited consideration: `boundedConsiderationProfiles` and `exactCapacityLinearProfiles` model
  incomplete preferences where unconsidered alternatives are incomparable. Complete Pareto, IIA
  social welfare functions do not exist at capacity `2 ≤ k < |X|`; informed Pareto fails even
  without completeness; allowing incomplete social output restores anonymous, neutral, Pareto,
  IIA, nondictatorial simple majority at capacity `2` (`capacityTwoMajorityRule`).
* Majority rule: the relation `majority P`, which need not be transitive (the Condorcet paradox).
* May's theorem: with two alternatives, the anonymous, neutral, positively responsive social
  welfare functions on linear profiles are majority rule, ties included.

## Tags

social choice, social welfare function, Arrow's theorem, May's theorem, majority rule, Condorcet
paradox
-/
