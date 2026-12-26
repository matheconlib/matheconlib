/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Competition.Pigou
public import MathEconLib.DynamicProgramming.StochasticBellman

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pricing persistent orbital exposure

Operators choose residual exposure once. In each period the whole exposed shell
incurs damage, then clears permanently with probability 1 - p. Inherited exposure
and the new release clear together. There are no further launches or interventions.

The Bellman value measures costs in positive units. Pigou damage subtracts the
cost of the inherited stock alone. The fee is posted once per unit of new exposure.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Competition.PersistentDebris

open MathEconLib.Probability MathEconLib.DynamicProgramming.StochasticBellman
open MathEconLib.Competition.Pigou NNReal

variable (p : unitInterval) (β : ℝ≥0) (hβ : β < 1)

/-- The only action is to let the existing cohort evolve. True means still present. -/
def passive (flow : ℝ) : Model Bool Unit where
  menu _ := {()}
  available _ := by simp
  reward s _ := if s then flow else 0
  row s _ := if s then FinDist.mixture p (FinDist.pure true) (FinDist.pure false)
    else FinDist.pure false

include hβ in
theorem denominator_pos : 0 < 1 - (β : ℝ) * p := by
  have h := mul_le_mul_of_nonneg_left p.property.2 β.coe_nonneg
  linarith [NNReal.coe_lt_one.mpr hβ]

/-- Discounted damage while present. Clearance occurs after the current loss. -/
theorem passive_value (flow : ℝ) :
    valueFunction (passive p flow) β hβ true = flow / (1 - (β : ℝ) * p) := by
  let v := valueFunction (passive p flow) β hβ
  have eqn (s : Bool) : v s = score (passive p flow) β v s () := by
    obtain ⟨a, _, ha⟩ := attained (passive p flow) β v s
    exact (congrFun (fixed (passive p flow) β hβ) s).symm.trans ha
  have hz := eqn false
  simp only [score, passive, Bool.false_eq_true, ↓reduceIte, FinDist.expect_pure, zero_add] at hz
  have hz' : v false = 0 := by
    apply (mul_eq_zero.mp (show (1 - (β : ℝ)) * v false = 0 by linarith)).resolve_left
    exact (sub_pos.mpr (NNReal.coe_lt_one.mpr hβ)).ne'
  have ht := eqn true
  simp only [score, passive, ↓reduceIte, FinDist.expect_mixture, FinDist.expect_pure,
    smul_eq_mul, hz', mul_zero, add_zero] at ht
  change v true = _
  apply (eq_div_iff (denominator_pos p β hβ).ne').2
  linarith

variable {I : Type*} (benefit : I → ℝ → ℝ) (stock k : ℝ)

/-- Total present cost of a shell with exposure x and quadratic flow damage. -/
def cost (x : ℝ) : ℝ := valueFunction (passive p (k * x ^ 2 / 2)) β hβ true

/-- Operators pay for the incremental harm above inherited exposure. -/
def release : Problem I where
  benefit := benefit
  damage t := cost p β hβ k (stock + t) - cost p β hβ k stock

/-- Marginal lifetime damage at aggregate new exposure t. -/
def fee (t : ℝ) : ℝ := k * (stock + t) / (1 - (β : ℝ) * p)

/-- Exact error from linearizing lifetime damage at s. -/
theorem support_gap (s t : ℝ) :
    (release p β hβ benefit stock k).damage t -
      ((release p β hβ benefit stock k).damage s + fee p β stock k s * (t - s)) =
        k * (t - s) ^ 2 / 2 / (1 - (β : ℝ) * p) := by
  simp only [release, cost, passive_value, fee]
  ring

/-- A profile responding to this fixed rate maximizes discounted net benefit. -/
theorem efficient [Fintype I] (hk : 0 ≤ k) (e : I → ℝ)
    (h : (release p β hβ benefit stock k).IsTaxResponse (fee p β stock k (∑ i, e i)) e) :
    e ∈ (release p β hβ benefit stock k).welfareMaximizers := by
  apply Problem.mem_welfareMaximizers_of_isTaxResponse h
  apply Problem.supportsDamageAt_iff.2
  intro t _
  apply sub_nonneg.mp
  rw [support_gap]
  exact div_nonneg (div_nonneg (mul_nonneg hk (sq_nonneg _)) (by norm_num))
    (denominator_pos p β hβ).le

/-- With certain persistence and discount one half, marginal damage doubles. -/
theorem permanent_fee (t : ℝ) :
    fee 1 (1 / 2) stock k t = 2 * (k * (stock + t)) := by
  norm_num [fee]
  ring

/-- A single operator with diminishing benefits from avoiding abatement. -/
def exampleShell : Problem Unit :=
  release 1 (1 / 2) (by norm_num) (fun _ x ↦ 6 * x - x ^ 2 / 2) 0 1

/-- The flow-only fee of three induces three units. The lifetime fee of four
induces two and recovers exactly 3/2 in discounted welfare. -/
theorem underpricing_loss :
    exampleShell.IsTaxResponse 3 (fun _ ↦ 3) ∧
    exampleShell.IsTaxResponse 4 (fun _ ↦ 2) ∧
    (fun _ ↦ 2) ∈ exampleShell.welfareMaximizers ∧
    exampleShell.welfare (fun _ ↦ 2) - exampleShell.welfare (fun _ ↦ 3) = 3 / 2 := by
  have h : exampleShell.IsTaxResponse 4 (fun _ ↦ 2) := by
    refine Problem.isTaxResponse_iff.2 fun _ ↦ ⟨by norm_num, fun x _ ↦ ?_⟩
    simp only [exampleShell, release, Set.mem_ofPred_eq]
    nlinarith [sq_nonneg (x - 2)]
  refine ⟨?_, h, ?_, ?_⟩
  · refine Problem.isTaxResponse_iff.2 fun _ ↦ ⟨by norm_num, fun x _ ↦ ?_⟩
    simp only [exampleShell, release, Set.mem_ofPred_eq]
    nlinarith [sq_nonneg (x - 3)]
  · unfold exampleShell
    apply efficient _ _ _ _ _ _ (by norm_num)
    rw [permanent_fee]
    norm_num
    exact h
  · norm_num [exampleShell, release, cost, passive_value, Problem.welfare, Problem.toProblem,
      MathEconLib.Competition.SupportingPrice.Problem.welfare,
      MathEconLib.Competition.SupportingPrice.Problem.totalBenefit,
      MathEconLib.Competition.SupportingPrice.Problem.aggregate]

end MathEconLibExamples.Competition.PersistentDebris
