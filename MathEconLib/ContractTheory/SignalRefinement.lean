/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ContractTheory.HiddenAction
public import MathEconLib.Probability.FinDist.Map
import Mathlib.Tactic.Linarith

/-!
# Deterministic information refinement of hidden-action wages

A deterministic coarse observation is the image of a finer contractible outcome
under a common observation map. A coarse wage lifts by composition. It preserves
expected wage and utility under **every** effort, hence effort incentives and
participation, while preserving pointwise limited liability and caps.

This is an implementability inclusion, not a converse, and does not presume that
the fine observation is conditionally redundant (see `RedundantSignal`). Principal
payoff is preserved when its gross return is also a function of the coarse outcome.
If two action laws have the same coarse image, no coarse contract can weakly
implement the strictly more costly action.

## References

* Bengt Holmström (1979), *Moral Hazard and Observability*.
* David Blackwell (1953), *Equivalent Comparisons of Experiments*.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.ContractTheory.HiddenAction

variable {A X Y : Type*}

section WageBounds

/-- Pulling a coarse nonnegative wage back along an observation map preserves limited
liability on all fine outcomes, including target-null outcomes. -/
theorem limitedLiability_comp (g : Y → X) {t : X → ℝ} (h : LimitedLiability t) :
    LimitedLiability (t ∘ g) :=
  fun y ↦ h (g y)

/-- Pulling a coarse capped wage back along the same map preserves its cap pointwise. -/
theorem transferCap_comp (g : Y → X) {B : ℝ} {t : X → ℝ} (h : TransferCap B t) :
    TransferCap B (t ∘ g) :=
  fun y ↦ h (g y)

end WageBounds

section Refinement

variable [Fintype X] [Fintype Y] [DecidableEq X]
variable (P : A → FinDist Y) (g : Y → X)

/-- Exact preservation of each effort's expected wage by the deterministic policy lift. -/
theorem expectedWage_comp (t : X → ℝ) (a : A) :
    (P a).expect (t ∘ g) = ((P a).map g).expect t :=
  (FinDist.expect_map (P a) g t).symm

/-- Every effort's utility is preserved, with arbitrary wage utility and effort costs. -/
theorem agentUtility_comp (u : ℝ → ℝ) (c : A → ℝ) (t : X → ℝ) :
    agentUtility P u c (t ∘ g) = agentUtility (fun a ↦ (P a).map g) u c t := by
  funext a
  simp only [agentUtility, FinDist.expect_map, Function.comp_def]

/-- All weak IC comparisons agree for the lifted wage. In particular, ties are unchanged. -/
theorem effortIC_comp_iff (u : ℝ → ℝ) (c : A → ℝ) (t : X → ℝ) (a : A) :
    EffortIC P u c (t ∘ g) a ↔ EffortIC (fun b ↦ (P b).map g) u c t a := by
  rw [effortIC_iff, effortIC_iff, agentUtility_comp]

/-- Participation at any fixed outside option is unchanged. -/
theorem participates_comp_iff (u : ℝ → ℝ) (c : A → ℝ) (outside : ℝ) (t : X → ℝ) (a : A) :
    Participates P u c outside (t ∘ g) a ↔
      Participates (fun b ↦ (P b).map g) u c outside t a := by
  rw [Participates, Participates, agentUtility_comp]

/-- If gross return depends only on the coarse observation, lifting both return and wage gives
the same principal payoff at each effort. -/
theorem principalPayoff_comp (r t : X → ℝ) (a : A) :
    principalPayoff P (r ∘ g) (t ∘ g) a =
      principalPayoff (fun b ↦ (P b).map g) r t a := by
  simp only [principalPayoff, FinDist.expect_map, Function.comp_def]

/-- Every coarse wage that implements an effort with participation, limited liability,
a pointwise cap, and a given expected-wage budget lifts to a feasible fine wage
with exactly the same expected wage. No existence or uniqueness of optimal contracts
is asserted. -/
theorem exists_feasible_comp (u : ℝ → ℝ) (c : A → ℝ) (outside B budget : ℝ)
    (a : A) (t : X → ℝ) (hic : EffortIC (fun b ↦ (P b).map g) u c t a)
    (hir : Participates (fun b ↦ (P b).map g) u c outside t a)
    (hLL : LimitedLiability t) (hcap : TransferCap B t)
    (hbudget : ((P a).map g).expect t ≤ budget) :
    ∃ w : Y → ℝ, EffortIC P u c w a ∧ Participates P u c outside w a ∧
      LimitedLiability w ∧ TransferCap B w ∧ (P a).expect w ≤ budget ∧
      (P a).expect w = ((P a).map g).expect t := by
  refine ⟨t ∘ g, (effortIC_comp_iff P g u c t a).2 hic,
    (participates_comp_iff P g u c outside t a).2 hir,
    limitedLiability_comp g hLL, transferCap_comp g hcap, ?_, expectedWage_comp P g t a⟩
  rw [expectedWage_comp]
  exact hbudget

/-- A strictly more costly action whose coarse outcome law is identical to a cheaper
action's is not weakly incentive compatible under any coarse wage or common utility. -/
theorem not_effortIC_of_map_eq (u : ℝ → ℝ) (c : A → ℝ) (t : X → ℝ) {a b : A}
    (heq : (P a).map g = (P b).map g) (hcost : c b < c a) :
    ¬ EffortIC (fun e ↦ (P e).map g) u c t a := by
  intro h
  have hle := effortIC_iff.mp h b
  simp only [agentUtility] at hle
  rw [heq] at hle
  linarith

end Refinement

end MathEconLib.ContractTheory.HiddenAction
