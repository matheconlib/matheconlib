/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.BellmanOperator

import Mathlib.Tactic.Linarith

/-!
# Bellman information order: value of expanded choice, strictness criterion

Two finite Markov decision problems with the same rewards and transitions,
where one feasible menu contains the other in every state. Read the larger
menu as finer information (more contingencies can be acted on), a relaxed
constraint, or an expanded choice set; `InformationLe D E` says `E` is at
least as informed as `D`. The Bellman form of the value of information:

* `bellman_le_bellman_of_informationLe`: the Bellman operator is monotone in
  the information order, at every discount, guess, and state — no contraction
  hypothesis needed.
* `optimalValue_le_optimalValue_of_informationLe` and
  `value_of_information_nonneg`: the optimal value is monotone in the
  information order; expanded choice never hurts.
* `lt_optimalValue_of_bellman_lt_optimalValue`: the strictness criterion. If
  some newly feasible action strictly improves on the less-informed optimal
  value in one Bellman step at some state, then the more-informed optimal
  value is strictly higher at that state. One-step strict improvement
  propagates to the fixed point, via the greedy policy.
* `optimalValue_eq_iff_bellman_eq`: the exact converse. The two optimal
  values agree everywhere if and only if no newly feasible action improves
  on the less-informed optimal value in one Bellman step. Together with the
  strictness criterion this characterizes when information has strictly
  positive value, state by state, by a finite one-step check.
* `policyValue_eq_of_informationLe`: a fixed policy has the same value in
  both problems; only the maximization sees the information order.

Bridge: the measurable-policy companion is
`MathEconLib.Berge.exists_measurable_maximizer_selector` — in a parameterized
problem with a Polish action space, the greedy maximizer whose existence the
finite theory takes from choice can be selected measurably in the parameter,
and `Berge.measurable_maximizer_selector_and_value_mono_of_subset` is the
same information-order monotonicity for Berge values. Finite menus here,
measurable selectors there; one order, two attainment regimes.

Exact label: classical dynamic-programming content (Bellman 1957; Blackwell
1965 monotonicity) assembled into an information-order characterization;
candidate-novel as a formalized bridge, not claimed as new mathematics.
Infinite-horizon verification against a probability space over histories is
not claimed: values are the Bellman fixed points of
`MathEconLib.DynamicProgramming.BellmanOperator`, as there.

## References

* Richard Bellman, *Dynamic Programming* (1957), Princeton University Press.
* David Blackwell, "Discounted Dynamic Programming", *Annals of Mathematical
  Statistics* 36(1) (1965), 226–235.
* David Blackwell, "Equivalent Comparisons of Experiments", *Annals of
  Mathematical Statistics* 24(2) (1953), 265–272 (information order).

## Tags

Bellman equation, information order, value of information, Blackwell
monotonicity, expanded choice, feasible menu monotonicity, strict value of
information, greedy policy, optimal value
-/

@[expose] public section

namespace MathEconLib.DynamicProgramming

open Filter
open scoped NNReal

variable {S A : Type*} [Fintype S]

namespace FiniteMarkovDecisionProblem

/-- **Information order** on finite Markov decision problems with common
rewards and transitions: `InformationLe D E` when every action feasible in
`D` is feasible in `E`, in every state. `E` is the more informed problem —
finer information, a larger menu, a relaxed constraint. -/
def InformationLe (D E : FiniteMarkovDecisionProblem S A) : Prop :=
  D.reward = E.reward ∧ D.transitionProb = E.transitionProb ∧
    ∀ s, D.feasible s ⊆ E.feasible s

theorem InformationLe.refl (D : FiniteMarkovDecisionProblem S A) :
    InformationLe D D :=
  ⟨rfl, rfl, fun _ => Finset.Subset.refl _⟩

theorem InformationLe.trans {D E F : FiniteMarkovDecisionProblem S A}
    (hDE : InformationLe D E) (hEF : InformationLe E F) :
    InformationLe D F :=
  ⟨hDE.1.trans hEF.1, hDE.2.1.trans hEF.2.1,
    fun s => (hDE.2.2 s).trans (hEF.2.2 s)⟩

/-- The one-period objective does not see the information order: rewards and
transitions are common data. Only feasibility — hence maximization — differs. -/
theorem objective_eq_of_informationLe {D E : FiniteMarkovDecisionProblem S A}
    (h : InformationLe D E) (β : ℝ≥0) (v : S → ℝ) (s : S) (a : A) :
    D.objective β v s a = E.objective β v s a := by
  unfold objective expectedContinuation
  rw [h.1, h.2.1]

/-- A policy feasible in the less-informed problem is feasible in the
more-informed problem. -/
theorem IsFeasiblePolicy.of_informationLe {D E : FiniteMarkovDecisionProblem S A}
    (h : InformationLe D E) {π : S → A} (hπ : D.IsFeasiblePolicy π) :
    E.IsFeasiblePolicy π :=
  fun s => h.2.2 s (hπ s)

/-- The fixed-policy operator does not see the information order. -/
theorem policyOperator_eq_of_informationLe {D E : FiniteMarkovDecisionProblem S A}
    (h : InformationLe D E) (π : S → A) (β : ℝ≥0) (v : S → ℝ) :
    D.policyOperator π β v = E.policyOperator π β v := by
  funext s
  exact objective_eq_of_informationLe h β v s (π s)

/-- **Bellman operator monotonicity in the information order.** Maximizing
over a larger feasible menu, with the same rewards and transitions, gives a
weakly larger Bellman value at every discount factor, value guess, and state.
No contraction hypothesis is needed for the one-step comparison. -/
theorem bellman_le_bellman_of_informationLe {D E : FiniteMarkovDecisionProblem S A}
    (h : InformationLe D E) (β : ℝ≥0) (v : S → ℝ) (s : S) :
    D.bellman β v s ≤ E.bellman β v s := by
  obtain ⟨a, ha, heq⟩ := D.exists_bellman_eq β v s
  rw [heq, objective_eq_of_informationLe h]
  exact E.objective_le_bellman β v s (h.2.2 s ha)

/-- A fixed policy has the same value in both problems: policy evaluation
does not see the information order, only policy improvement does. -/
theorem policyValue_eq_of_informationLe {D E : FiniteMarkovDecisionProblem S A}
    (h : InformationLe D E) (π : S → A) (β : ℝ≥0) (hβ : β < 1) :
    D.policyValue π β hβ = E.policyValue π β hβ := by
  apply E.eq_policyValue
  rw [← policyOperator_eq_of_informationLe h]
  exact D.policyOperator_policyValue π β hβ

/-- **Optimal value monotonicity in the information order** (value of
expanded choice): the more-informed problem's optimal value is weakly higher
in every state. The less-informed optimal policy remains feasible, with the
same policy value, and no feasible policy beats the more-informed optimum. -/
theorem optimalValue_le_optimalValue_of_informationLe
    {D E : FiniteMarkovDecisionProblem S A} (h : InformationLe D E)
    (β : ℝ≥0) (hβ : β < 1) (s : S) :
    D.optimalValue β hβ s ≤ E.optimalValue β hβ s := by
  obtain ⟨π, hπ, hπval⟩ := D.exists_optimal_policy β hβ
  calc D.optimalValue β hβ s
      = E.policyValue π β hβ s := by
        rw [← hπval, policyValue_eq_of_informationLe h]
    _ ≤ E.optimalValue β hβ s :=
        E.policyValue_le_optimalValue (hπ.of_informationLe h) β hβ s

/-- **Value of information is nonnegative**, state by state: expanding the
feasible menu (finer information) never lowers the optimal value. -/
theorem value_of_information_nonneg {D E : FiniteMarkovDecisionProblem S A}
    (h : InformationLe D E) (β : ℝ≥0) (hβ : β < 1) (s : S) :
    0 ≤ E.optimalValue β hβ s - D.optimalValue β hβ s :=
  sub_nonneg.mpr (optimalValue_le_optimalValue_of_informationLe h β hβ s)

/-- The greedy policy of the more-informed problem at the less-informed
optimal value attains at least the one-step Bellman improvement everywhere:
`E.bellman β (D.optimalValue β hβ) ≤ E.optimalValue β hβ`. One-step
improvement is a lower bound on the fixed-point improvement. -/
theorem bellman_optimalValue_le_optimalValue_of_informationLe
    {D E : FiniteMarkovDecisionProblem S A} (h : InformationLe D E)
    (β : ℝ≥0) (hβ : β < 1) (s : S) :
    E.bellman β (D.optimalValue β hβ) s ≤ E.optimalValue β hβ s := by
  set v := D.optimalValue β hβ with hvdef
  set π := E.greedyPolicy β v with hπdef
  -- `v ≤ E.policyOperator π β v`, since `v = D.bellman β v ≤ E.bellman β v`.
  have hle : ∀ t, v t ≤ E.policyOperator π β v t := by
    intro t
    rw [hπdef, E.policyOperator_greedyPolicy]
    calc v t = D.bellman β v t := by
          rw [hvdef]
          exact (congrFun (D.bellman_optimalValue β hβ) t).symm
      _ ≤ E.bellman β v t := bellman_le_bellman_of_informationLe h β v t
  have hvle : ∀ t, v t ≤ E.policyValue π β hβ t :=
    fun t => E.le_policyValue_of_le_policyOperator π β hβ hle t
  calc E.bellman β v s
      = E.policyOperator π β v s := by
        rw [hπdef, E.policyOperator_greedyPolicy]
    _ ≤ E.policyOperator π β (E.policyValue π β hβ) s :=
        E.policyOperator_mono hvle β s
    _ = E.policyValue π β hβ s :=
        congrFun (E.policyOperator_policyValue π β hβ) s
    _ ≤ E.optimalValue β hβ s :=
        E.policyValue_le_optimalValue (E.greedyPolicy_feasible β v) β hβ s

/-- **Strict value of information criterion.** If one Bellman step of the
more-informed problem strictly improves on the less-informed optimal value
at some state — some newly feasible action is strictly better there, given
the less-informed continuation values — then the more-informed optimal value
is strictly higher at that state. Strict one-step improvement propagates to
the fixed point. -/
theorem lt_optimalValue_of_bellman_lt_optimalValue
    {D E : FiniteMarkovDecisionProblem S A} (h : InformationLe D E)
    (β : ℝ≥0) (hβ : β < 1) {s : S}
    (hstrict : D.optimalValue β hβ s <
      E.bellman β (D.optimalValue β hβ) s) :
    D.optimalValue β hβ s < E.optimalValue β hβ s :=
  hstrict.trans_le
    (bellman_optimalValue_le_optimalValue_of_informationLe h β hβ s)

/-- **Exact characterization of zero value of information.** The optimal
values of the less- and more-informed problems agree everywhere if and only
if no newly feasible action improves on the less-informed optimal value in
one Bellman step: `E.bellman β (D.optimalValue β hβ) = D.optimalValue β hβ`.
Whether information has strictly positive value somewhere is decidable by
this finite one-step check at the less-informed fixed point. -/
theorem optimalValue_eq_iff_bellman_eq
    {D E : FiniteMarkovDecisionProblem S A} (_h : InformationLe D E)
    (β : ℝ≥0) (hβ : β < 1) :
    E.optimalValue β hβ = D.optimalValue β hβ ↔
      E.bellman β (D.optimalValue β hβ) = D.optimalValue β hβ := by
  constructor
  · intro heq
    rw [← heq]
    exact E.bellman_optimalValue β hβ
  · intro hfix
    exact (E.eq_optimalValue β hβ hfix).symm

end FiniteMarkovDecisionProblem

end MathEconLib.DynamicProgramming
