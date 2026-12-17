/-
Copyright (c) 2026 Jingyuan Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingyuan Li
-/
module

public import MathEconLib

/-!
# Event-weighted conditional expectations through the public import

Compile-time pins for the event-weighted identities of `FinDist.ConditionalOn` and
`FinDist.ConditionalExpect`, reached only through the public root `MathEconLib`. The expectation
pins are stated for an arbitrary real module `V`, so narrowing a module-valued signature fails the
build. The examples evaluate the identity at a vector-valued payoff on an event with mass strictly
between zero and one, and on a null event, where the fallback distribution is multiplied by zero.
-/

@[expose] public section

open MathEconLib.Probability

variable {α : Type*} [Fintype α] {V : Type*} [AddCommMonoid V] [Module ℝ V]

/-! ### Pins -/

example (d : FinDist α) (e : Set α) [DecidablePred (· ∈ e)] (x : α) :
    d.probEvent e * d.condProb e x = if x ∈ e then d x else 0 :=
  FinDist.probEvent_mul_condProb d e x

example (d : FinDist α) (e : Set α) [DecidablePred (· ∈ e)] (x : α) :
    d.probEvent e * (d.conditionalOnOrSelf e) x = if x ∈ e then d x else 0 :=
  FinDist.probEvent_mul_conditionalOnOrSelf_apply d e x

example (d : FinDist α) (e : Set α) [DecidablePred (· ∈ e)] (f : α → V) :
    d.probEvent e • (d.conditionalOnOrSelf e).expect f =
      d.expect (fun x ↦ if x ∈ e then f x else 0) :=
  FinDist.probEvent_smul_expect_conditionalOnOrSelf d e f

example {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [∀ i, Fintype (β i)]
    [∀ i, DecidableEq (β i)] (d : FinDist (∀ i, β i)) (i : ι) (b : β i)
    (f : (∀ i, β i) → V) :
    d.marginalD i b • (d.conditionalOnOrSelf {y | y i = b}).expect f =
      d.expect (fun x ↦ if x i = b then f x else 0) :=
  FinDist.marginalD_smul_expect_conditionalOnOrSelf d i b f

example {S : Type*} [Fintype S] [DecidableEq S] (d : FinDist α) (observe : α → S)
    (f : S → α → V) :
    d.expect (fun a ↦ f (observe a) a) =
      ∑ s, d.expect (fun a ↦ if observe a = s then f s a else 0) :=
  d.expect_eq_sum_expect_indicator observe f

example {S : Type*} [Fintype S] [DecidableEq S] (d : FinDist α) (observe : α → S)
    (f : S → α → V) :
    d.expect (fun a ↦ f (observe a) a) =
      ∑ s, d.probEvent {a | observe a = s} •
        (d.conditionalOnOrSelf {a | observe a = s}).expect (f s) :=
  d.expect_eq_sum_probEvent_smul_expect_conditionalOnOrSelf observe f

/-! ### Examples -/

namespace MathEconLibTest.FinDistWeightedConditional

/-- A vector-valued payoff on two outcomes. -/
def payoff : Fin 2 → ℝ × ℝ := ![(2, 4), (6, 0)]

/-- Under the uniform law on two outcomes, the event `{0}` has mass `1 / 2`, strictly between zero
and one. Its weighted conditional expectation keeps half of the payoff at `0`. -/
example :
    (FinDist.uniform : FinDist (Fin 2)).probEvent {x | x = 0} •
        ((FinDist.uniform : FinDist (Fin 2)).conditionalOnOrSelf {x | x = 0}).expect payoff =
      ((1 : ℝ), (2 : ℝ)) := by
  rw [FinDist.probEvent_smul_expect_conditionalOnOrSelf, FinDist.expect_eq_sum,
    Fin.sum_univ_two]
  norm_num [FinDist.uniform_apply, payoff, Prod.ext_iff]

/-- The event `{1}` is null under the point mass at `0`. The weighted conditional expectation is
zero even though the totalized conditional falls back to the point mass itself. -/
example :
    (FinDist.pure (0 : Fin 2)).probEvent {x | x = 1} •
        ((FinDist.pure (0 : Fin 2)).conditionalOnOrSelf {x | x = 1}).expect payoff = 0 := by
  rw [FinDist.probEvent_smul_expect_conditionalOnOrSelf, FinDist.expect_pure]
  simp

end MathEconLibTest.FinDistWeightedConditional
