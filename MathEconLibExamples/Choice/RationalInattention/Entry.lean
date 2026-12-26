/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.RationalInattention.Optimality

/-!
# A fixed point that fails entry screening

The outside action is `false` and pays zero. The inside action has lower prior
mean utility, but information makes its inclusion profitable.
-/

@[expose] public section

noncomputable section
open MathEconLib.Probability MathEconLib.Choice.RI
namespace MathEconLib.Examples.Choice.RationalInattention.Entry

def prior : FinDist Bool :=
  ⟨fun _ ↦ 1 / 2, by intro ω; norm_num, by norm_num [Fintype.sum_bool]⟩

def utility (ω j : Bool) : ℝ :=
  if j then (if ω then Real.log 3 else -Real.log 4) else 0

def outside : FinDist Bool := FinDist.pure false

def optimum : FinDist Bool :=
  ⟨fun j ↦ if j then 5 / 12 else 7 / 12,
    by intro j; cases j <;> norm_num, by norm_num [Fintype.sum_bool]⟩

private theorem exp_utility (ω j : Bool) :
    Real.exp (utility ω j) = if j then (if ω then 3 else 1 / 4) else 1 := by
  cases ω <;> cases j <;>
    norm_num [utility, Real.exp_neg, Real.exp_log]

theorem outside_fixed : prior.finMixture (policy outside utility) = outside := by
  apply FinDist.ext
  intro j
  cases j <;> norm_num [-FinDist.pmf_eq_coe, FinDist.pmf,
    FinDist.finMixture, policy, tilt, partition, outside,
    FinDist.pure_pmf, Fintype.sum_bool, exp_utility, prior]

theorem outside_score_inside : score prior utility outside true = 13 / 8 := by
  norm_num [-FinDist.pmf_eq_coe, FinDist.pmf, score,
    FinDist.expect, Fintype.sum_bool, partition, outside,
    FinDist.pure_pmf, exp_utility, prior]

theorem outside_not_certified : ¬ Certified prior utility outside := by
  intro h
  have hh := h true
  rw [outside_score_inside] at hh
  norm_num at hh

theorem inside_mean_lt_outside :
    prior.expect (fun ω ↦ utility ω true) < prior.expect (fun ω ↦ utility ω false) := by
  have h : Real.log (3 : ℝ) < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  simp only [FinDist.expect, Fintype.sum_bool, utility, Bool.false_eq_true,
    ↓reduceIte, smul_eq_mul]
  change (1 / 2 : ℝ) * Real.log 3 + (1 / 2 : ℝ) * -Real.log 4 <
    (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 0
  linarith

theorem optimum_inside_mass : optimum.pmf true = 5 / 12 := rfl

theorem optimum_outside_mass : optimum.pmf false = 7 / 12 := rfl

theorem optimum_score (j : Bool) : score prior utility optimum j = 1 := by
  cases j <;> norm_num [-FinDist.pmf_eq_coe, FinDist.pmf, score,
    FinDist.expect, Fintype.sum_bool, partition,
    exp_utility, prior, optimum]

theorem optimum_certified : Certified prior utility optimum := by
  intro j
  exact le_of_eq (optimum_score j)

theorem optimum_policy_high : (policy optimum utility true).pmf true = 15 / 22 := by
  norm_num [-FinDist.pmf_eq_coe, FinDist.pmf, policy, tilt, partition,
    Fintype.sum_bool, exp_utility, optimum]

theorem optimum_policy_low : (policy optimum utility false).pmf true = 5 / 33 := by
  norm_num [-FinDist.pmf_eq_coe, FinDist.pmf, policy, tilt, partition,
    Fintype.sum_bool, exp_utility, optimum]

theorem outside_fails : ¬ Optimal prior utility (policy outside utility) := by
  intro h
  exact outside_not_certified (outside_fixed ▸ ((optimal_iff prior utility _).mp h).2)

theorem solution : Optimal prior utility (policy optimum utility) :=
  policy_optimal prior utility optimum optimum_certified

theorem strict_improvement :
    net prior utility (policy outside utility) < net prior utility (policy optimum utility) := by
  apply lt_of_le_of_ne (solution _)
  intro he
  exact outside_fails fun r ↦ (solution r).trans he.ge

end MathEconLib.Examples.Choice.RationalInattention.Entry
