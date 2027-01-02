/-
Copyright (c) 2026 Daniel Lyng, Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng, Arthur Freitas Ramos
-/
module

public import MathEconLib.Mechanism.Core.Environment
public import Mathlib.Order.Filter.Extr

/-!
# Incentives, participation, efficiency, and budget balance

Dominant-strategy incentive compatibility requires truthful reporting to maximize each agent's
utility at every true type profile, whatever the other agents report. Ex-post individual
rationality requires nonnegative utility when everyone reports truthfully, with outside utility
normalized to zero. Efficiency requires the outcome at each truthful profile to maximize total
value over the outcome space.

The incentive, participation and welfare properties below specialize their economic concepts to
a quasilinear environment, whose valuations may depend on the full true type profile. Strong budget
balance and no deficit constrain aggregate transfers at every action profile, for direct or
indirect mechanisms.

## Main definitions

* `DirectMechanism.IsDSIC`: Truthful reporting weakly dominates every own report.
* `DirectMechanism.IsExPostIR`: Truthful participation gives every agent nonnegative utility.
* `DirectMechanism.IsEfficient`: Truthful outcomes maximize total value.
* `Mechanism.IsBudgetBalanced`: Aggregate signed transfers are zero at every action profile.
* `Mechanism.IsNoDeficit`: Aggregate signed transfers are nonpositive at every action profile.

## Main statements

* `DirectMechanism.isDSIC_ofPrivate_iff`: Under private values, DSIC is equivalent to optimality of
  truthful reporting at every true type and fixed profile of opponents' reports.
* `DirectMechanism.IsDSIC.slice`: Under private values, DSIC makes truthful reporting optimal on
  each agent's slice.
* `DirectMechanism.IsDSIC.payment_eq_of_outcome_eq`: Under DSIC, two own reports with the same
  outcome at fixed reports of the others carry the same payment.
* `DirectMechanism.isEfficient_iff`: Efficiency is equivalent to weakly exceeding the total value
  of every alternative outcome at each truthful profile.
* `Mechanism.isBudgetBalanced_iff_revenue_eq_zero`: Strong budget balance is equivalent to zero
  designer revenue at every action profile.
* `Mechanism.isNoDeficit_iff_revenue_nonneg`: No deficit is equivalent to nonnegative designer
  revenue at every action profile.
* `Mechanism.IsBudgetBalanced.isNoDeficit`: Strong budget balance implies no deficit.

## Tags

mechanism design, incentive compatibility, individual rationality, efficiency, budget balance
-/

@[expose] public section

universe uI uT uA uO

namespace MathEconLib.Mechanism

variable {I : Type uI} {T : I → Type uT} {A : I → Type uA} {O : Type uO}

namespace DirectMechanism

variable (E : QuasilinearEnvironment I T O) (M : DirectMechanism I T O)

/-- Quasilinear dominant-strategy incentive compatibility of the reporting mechanism `M` under
valuations `E`.

For every agent and full true type profile `θ`, reporting `θ i` gives at least as much utility as
any own report, at any fixed profile of the other agents' reports. The entire true profile `θ` is
held fixed in the comparison, allowing values to depend on other agents' types. -/
def IsDSIC [DecidableEq I] : Prop :=
  ∀ i (θ r : Profile T),
    E.utility M i θ r ≤ E.utility M i θ (Function.update r i (θ i))

/-- Under private values, a mechanism is dominant-strategy incentive compatible exactly when
truthful reporting maximizes each agent's utility over its own reports, for every true type and
fixed profile of the other agents' reports. -/
theorem isDSIC_ofPrivate_iff [DecidableEq I] (v : (i : I) → T i → O → ℝ)
    (M : DirectMechanism I T O) :
    IsDSIC (.ofPrivate v) M ↔ ∀ i (r : Profile T) (t : T i),
      v i t (M.outcome r) - M.payment i r ≤
        v i t (M.outcome (Function.update r i t)) - M.payment i (Function.update r i t) := by
  simp only [IsDSIC, QuasilinearEnvironment.utility_eq_value_sub_payment,
    QuasilinearEnvironment.value_ofPrivate]
  constructor
  · intro h i r t
    simpa using h i (Function.update r i t) r
  · intro h i θ r
    exact h i r (θ i)

/-- In a DSIC mechanism under private values, reporting the true type is optimal for each agent
when the other agents' reports are held fixed. -/
theorem IsDSIC.slice [DecidableEq I] {v : (i : I) → T i → O → ℝ} {M : DirectMechanism I T O}
    (hM : IsDSIC (.ofPrivate v) M) (i : I) (r : Profile T) (t s : T i) :
    v i t (M.outcome (Function.update r i s)) - M.payment i (Function.update r i s) ≤
      v i t (M.outcome (Function.update r i t)) - M.payment i (Function.update r i t) := by
  simpa using (isDSIC_ofPrivate_iff v M).1 hM i (Function.update r i s) t

variable {E M} in
/-- Under dominant-strategy incentive compatibility, two own reports that give the same outcome
at fixed reports of the others carry the same payment. Each report is optimal for a true type
profile that assigns it to the agent, and the value of the common outcome cancels from both
comparisons. -/
theorem IsDSIC.payment_eq_of_outcome_eq [DecidableEq I] (hM : IsDSIC E M) (i : I)
    (r : Profile T) {s t : T i}
    (h : M.outcome (Function.update r i s) = M.outcome (Function.update r i t)) :
    M.payment i (Function.update r i s) = M.payment i (Function.update r i t) := by
  have hs := hM i (Function.update r i s) (Function.update r i t)
  have ht := hM i (Function.update r i t) (Function.update r i s)
  simp only [QuasilinearEnvironment.utility_eq_value_sub_payment, Function.update_idem,
    Function.update_self, h, sub_le_sub_iff_left] at hs ht
  exact le_antisymm hs ht

/-- Quasilinear ex-post individual rationality of the reporting mechanism `M` under valuations `E`.
At every true type profile, every agent has nonnegative utility when all agents report truthfully,
with outside utility normalized to zero. -/
def IsExPostIR : Prop := ∀ i θ, 0 ≤ E.utility M i θ θ

/-- Total-value efficiency of the reporting mechanism `M` under valuations `E`: At every true type
profile, the outcome selected when everyone reports truthfully maximizes total value over all
outcomes in `O`.
Total value is the sum of agents' values, excluding transfers. For a fixed feasible outcome set,
see `DirectMechanism.IsTotalValueMaximizingOn` in `MathEconLib.Mechanism.Choice`. -/
def IsEfficient [Fintype I] : Prop :=
  ∀ θ, IsMaxOn (E.totalValue θ) Set.univ (M.outcome θ)

/-- Efficiency expressed as the welfare comparison with every alternative outcome. -/
theorem isEfficient_iff [Fintype I] :
    IsEfficient E M ↔ ∀ θ o, E.totalValue θ o ≤ E.totalValue θ (M.outcome θ) := by
  simp only [IsEfficient, isMaxOn_iff, Set.mem_univ, forall_const]

end DirectMechanism

variable (M : Mechanism I A O)

/-- Strong budget balance: Agents' signed transfers sum to zero at every action profile. -/
def IsBudgetBalanced [Fintype I] : Prop := ∀ a, ∑ i, M.transfer i a = 0

/-- No deficit: The designer never pays out on net at any action profile. -/
def IsNoDeficit [Fintype I] : Prop := ∀ a, ∑ i, M.transfer i a ≤ 0

/-- Strong budget balance holds exactly when the designer's revenue is zero at every action
profile. -/
theorem isBudgetBalanced_iff_revenue_eq_zero [Fintype I] :
    M.IsBudgetBalanced ↔ ∀ a, M.revenue a = 0 := by
  simp only [IsBudgetBalanced, revenue, neg_eq_zero]

/-- No deficit holds exactly when the designer's revenue is nonnegative at every action profile. -/
theorem isNoDeficit_iff_revenue_nonneg [Fintype I] :
    M.IsNoDeficit ↔ ∀ a, 0 ≤ M.revenue a := by
  simp only [IsNoDeficit, revenue, neg_nonneg]

/-- A budget-balanced mechanism never runs a deficit. -/
theorem IsBudgetBalanced.isNoDeficit [Fintype I] (h : M.IsBudgetBalanced) :
    M.IsNoDeficit := fun a => le_of_eq (h a)

end MathEconLib.Mechanism

end
