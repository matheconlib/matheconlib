/-
Copyright (c) 2026 Yoon-Jong Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoon-Jong Lee
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Order.Filter.Extr

/-!
# Finite hidden-action contract primitives

This module defines the finite evaluation and feasibility predicates for a single-principal,
single-agent hidden-action contracting problem with an outcome-contingent wage `t : Outcome → ℝ`
and a proposed target effort `a : Action`.

## Mathematical and economic model

The principal commits to a wage schedule `t : Outcome → ℝ` on the observed, contractible finite
outcome type `Outcome`. Before exerting hidden effort, the agent chooses whether to accept the
contract or take an explicit outside option `outside : ℝ`. Given action-indexed outcome laws
`P : Action → FinDist Outcome`, a common wage utility `u : ℝ → ℝ`, and an additive effort cost
`c : Action → ℝ`, the agent's ex-ante expected utility from exerting effort `a` is
`agentUtility P u c t a = (P a).expect (u ∘ t) - c a`.

Risk-neutral agent utility specializes to `u := id`. A risk-neutral principal with gross return
`r : Outcome → ℝ` receives ex-ante expected payoff `(P a).expect (fun o ↦ r o - t o)`, which
decomposes as `(P a).expect r - (P a).expect t` by `FinDist.expect_sub`.

* `EffortIC` requires target effort `a` to weakly maximize `agentUtility P u c t` over all actions
  in `Action` (`IsMaxOn (agentUtility P u c t) Set.univ a`), permitting ties. To restrict feasible
  deviations to a subset of efforts, instantiate `Action` with the corresponding subtype.
* `Participates` compares `agentUtility P u c t a` with the explicit ex-ante reservation utility
  `outside` in the same utility units, before stochastic outcome realization.
* `LimitedLiability` (`∀ o, 0 ≤ t o`) and `TransferCap` (`∀ o, t o ≤ B`) are stated pointwise on
  `Outcome`, because a deviation effort may put positive probability on an outcome that has
  probability zero under the target effort.

Selection among optimal efforts, feasibility over a chosen contract class, and optimization belong
to downstream clients.

## Main definitions

* `MathEconLib.ContractTheory.HiddenAction.agentUtility`: ex-ante agent utility
  `(P a).expect (u ∘ t) - c a`.
* `MathEconLib.ContractTheory.HiddenAction.principalPayoff`: risk-neutral principal expected payoff
  `(P a).expect (fun o ↦ r o - t o)`.
* `MathEconLib.ContractTheory.HiddenAction.EffortIC`: weak target-effort incentive compatibility via
  `IsMaxOn`.
* `MathEconLib.ContractTheory.HiddenAction.Participates`: ex-ante participation against an explicit
  reservation utility.
* `MathEconLib.ContractTheory.HiddenAction.LimitedLiability`: pointwise nonnegativity of wages.
* `MathEconLib.ContractTheory.HiddenAction.TransferCap`: pointwise upper bound on wages.

## Main statements

* `MathEconLib.ContractTheory.HiddenAction.effortIC_iff`: `EffortIC` expressed as weak dominance
  over every deviation effort.

## References

* Sanford J. Grossman and Oliver D. Hart (1983), *An Analysis of the Principal–Agent Problem*,
  *Econometrica* **51**(1), 7–45. [DOI: 10.2307/1912246](https://doi.org/10.2307/1912246).
* Andreu Mas-Colell, Michael D. Whinston, and Jerry R. Green (1995), *Microeconomic Theory*,
  Oxford University Press, §14.B.
* Eden Saig, Inbal Talgam-Cohen, and Yael Tolkowsky (2026), *Multitask Contracts: Realizing the
  Value of Bundling*, §2. <https://arxiv.org/html/2612.06008v1#S2>. Section 2 allows a general
  joint outcome law across tasks, whereas `MathEconLibExamples.ContractTheory.HiddenAction` uses
  its independent-task specialization via `FinDist.productD`.

## Tags

contract theory, principal-agent, moral hazard, hidden action, incentive compatibility,
limited liability
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.ContractTheory.HiddenAction

section Evaluation

variable {Action Outcome : Type*} [Fintype Outcome]

/-- Ex-ante expected utility of an agent facing outcome-contingent wage `t` and exerting effort
`a`, under outcome laws `P`, common wage utility `u`, and additive effort cost `c`:
`(P a).expect (u ∘ t) - c a`. Risk-neutral agent utility specializes to `u := id`. -/
noncomputable def agentUtility (P : Action → FinDist Outcome) (u : ℝ → ℝ) (c : Action → ℝ)
    (t : Outcome → ℝ) (a : Action) : ℝ :=
  (P a).expect (u ∘ t) - c a

/-- Ex-ante expected payoff of a risk-neutral principal with gross return `r`, outcome-contingent
wage `t`, and agent effort `a`: `(P a).expect (fun o ↦ r o - t o)`.

By `FinDist.expect_sub`, this equals `(P a).expect r - (P a).expect t`. -/
noncomputable def principalPayoff (P : Action → FinDist Outcome) (r : Outcome → ℝ)
    (t : Outcome → ℝ) (a : Action) : ℝ :=
  (P a).expect (fun o ↦ r o - t o)

/-- Weak target-effort incentive compatibility: exerting `a` maximizes the agent's ex-ante expected
utility `agentUtility P u c t` over all actions in `Action`.

Weak IC permits ties among optimal efforts. To restrict feasible deviations to a subset of efforts,
instantiate `Action` with the corresponding subtype. -/
def EffortIC (P : Action → FinDist Outcome) (u : ℝ → ℝ) (c : Action → ℝ)
    (t : Outcome → ℝ) (a : Action) : Prop :=
  IsMaxOn (agentUtility P u c t) Set.univ a

/-- Weak target-effort incentive compatibility expressed as the utility comparison against every
deviation effort. -/
theorem effortIC_iff {P : Action → FinDist Outcome} {u : ℝ → ℝ} {c : Action → ℝ}
    {t : Outcome → ℝ} {a : Action} :
    EffortIC P u c t a ↔ ∀ a', agentUtility P u c t a' ≤ agentUtility P u c t a :=
  isMaxOn_univ_iff

/-- Ex-ante participation (individual rationality) at target effort `a` against the explicit
reservation utility `outside`, evaluated before stochastic outcome realization.

The baseline `outside` is measured in the same utility units as `agentUtility`. Setting
`outside = 0` recovers the zero-outside-option normalization. -/
def Participates (P : Action → FinDist Outcome) (u : ℝ → ℝ) (c : Action → ℝ)
    (outside : ℝ) (t : Outcome → ℝ) (a : Action) : Prop :=
  outside ≤ agentUtility P u c t a

end Evaluation

section WageBounds

variable {Outcome : Type*}

/-- Pointwise limited liability: the wage schedule `t` is nonnegative at every contractible
outcome, including outcomes that have probability zero under a target effort. -/
def LimitedLiability (t : Outcome → ℝ) : Prop :=
  ∀ o, 0 ≤ t o

/-- Pointwise transfer cap: the wage schedule `t` is bounded above by `B` at every contractible
outcome, including outcomes that have probability zero under a target effort. -/
def TransferCap (B : ℝ) (t : Outcome → ℝ) : Prop :=
  ∀ o, t o ≤ B

end WageBounds

end MathEconLib.ContractTheory.HiddenAction
