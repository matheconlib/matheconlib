/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.DynamicChoice.ChoiceRule
public import MathEconLibExamples.Econometrics.DynamicChoice.Supply

/-!
# Connecting consumer decisions to firm deviations

A public state can include the distribution of holdings. The private index can
encode a type, a holding, beliefs, or all three. A policy specifies future
profiles. A firm deviating today faces a fresh consumer choice at its proposed
profile, with the same policy used for subsequent decisions.

The equivalence below eliminates the conditional consumer value. It neither
selects among supply equilibria nor asserts existence of a price policy.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability
open scoped NNReal

namespace MathEconLib.Examples.Econometrics.DynamicChoice

variable {H S P A Y I : Type*} [Fintype A]

/-- The return and discounted transition are allowed to change with the quoted
profile. Aggregation may report a vector of shares, next holdings, or both. -/
structure Demand (H S P A Y : Type*) [Fintype A] where
  /-- Utility accruing before the next decision at the current quote. -/
  reward : H × S → P → A → ℝ
  /-- Discounted value of the post-choice state at the current quote. -/
  future : H × S → P → A → (H × S → ℝ) → ℝ
  /-- Within-menu choice, which may depend on both state and quote. -/
  rule : H × S → P → ChoiceRule A
  /-- Convert private choice laws into outcomes seen by firms. -/
  aggregate : S → P → (H → FinDist A) → Y

namespace Demand

variable (D : Demand H S P A Y)

/-- Follow the candidate policy in every state. -/
def problem (π : S → P) : Problem (H × S) A where
  reward x := D.reward x (π x.2)
  future x := D.future x (π x.2)
  surplus x := (D.rule x (π x.2)).surplus

/-- Evaluate a potentially different current quote. A one-time change may also
change the distribution of tomorrow's state. -/
def atQuote (v : H × S → ℝ) (s : S) (p : P) (h : H) : FinDist A :=
  (D.rule (h, s) p).law (fun a => D.reward (h, s) p a + D.future (h, s) p a v)

/-- The outcome map needed for all unilateral deviations. -/
def response (v : H × S → ℝ) (s : S) (p : P) := D.aggregate s p (D.atQuote v s p)

theorem at_policy (π : S → P) (v : H × S → ℝ) (s : S) (h : H) :
    D.atQuote v s (π s) h =
      (D.rule (h, s) (π s)).law ((D.problem π).score v (h, s)) := rfl

/-- A weighted population of private states produces action shares of total mass one. -/
def shares [Fintype H] (weights : FinDist H) (law : H → FinDist A) : FinDist A :=
  FinDist.finMixture weights law

variable [Fintype S]

/-- Consistency of consumer values and the firms' stationary deviation conditions. -/
def IsConsistent (M : Supply.Primitives I S P Y) (π : S → P) (V : I → S → ℝ)
    (v : H × S → ℝ) : Prop :=
  (D.problem π).step v = v ∧ Supply.IsEquilibrium M (D.response v) π V

variable [Fintype H]

/-- A conditional demand contraction yields a unique response at every current
profile, including those never chosen by the firms. -/
theorem response_unique (π : S → P) {q : ℝ≥0} (hq : q < 1) (hb : (D.problem π).Bound q)
    {v w : H × S → ℝ} (hv : (D.problem π).step v = v) (hw : (D.problem π).step w = w) :
    D.response v = D.response w := by
  rw [((D.problem π).existsUnique_value hq hb).unique hv hw]

/-- Reduce the joint conditions to the firm's problem with a solved demand side. -/
theorem consistent_iff (M : Supply.Primitives I S P Y) (π : S → P) (V : I → S → ℝ)
    {q : ℝ≥0} (hq : q < 1) (hb : (D.problem π).Bound q) :
    (∃ v, D.IsConsistent M π V v) ↔
      Supply.IsEquilibrium M (D.response ((D.problem π).value hq hb)) π V := by
  constructor
  · rintro ⟨v, hv, hs⟩
    rw [← D.response_unique π hq hb hv ((D.problem π).fixed hq hb)]
    exact hs
  · exact fun h => ⟨_, (D.problem π).fixed hq hb, h⟩

end Demand

end MathEconLib.Examples.Econometrics.DynamicChoice
