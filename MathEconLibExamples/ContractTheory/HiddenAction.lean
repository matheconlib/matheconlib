/-
Copyright (c) 2026 Yoon-Jong Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoon-Jong Lee
-/
module

public import MathEconLib.ContractTheory.HiddenAction
public import MathEconLib.Probability.FinDist.Simplex

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum

/-!
# Finite hidden-action contracts: worked examples

Checked applications of the finite hidden-action primitives in
`MathEconLib.ContractTheory.HiddenAction`:

* **Two-action, two-outcome model** (`p_H = 3/4`, `p_L = 1/4`, `c_H = 1/2`, `c_L = 0`,
  `outside = 3/4`, `B = 2`, risk-neutral `u := id`):
  - wage `(0, 3/2)` satisfies high-effort `EffortIC` without `Participates`;
  - constant wage `(3/2, 3/2)` satisfies `Participates` without high-effort `EffortIC`;
  - wage `(1/2, 3/2)` achieves an effort tie at the reservation level `3/4`, and its risk-neutral
    principal payoff decomposes via `FinDist.expect_sub`;
  - wages `(-1/2, 3/2)` and `(1/2, 5/2)` separate `LimitedLiability` from `TransferCap 2`.
* **Target-null deviation** (`p_H = 1`, `p_L = 1/2`): failure has mass `0` under high effort and
  mass `1/2` under low effort. A wage negative on failure can satisfy `EffortIC`, `Participates`,
  and nonnegativity on the target support while violating pointwise `LimitedLiability`; a wage above
  the cap on failure violates pointwise `TransferCap` and breaks `EffortIC` because low effort puts
  positive mass on that target-null outcome.
* **Two-labeled-task client** (`Action := Fin 2 → Bool`, `Outcome := Fin 2 → Bool`,
  independent-task specialization via `FinDist.productD` of Saig–Talgam-Cohen–Tolkowsky 2026
  §2's general joint-outcome model): a bundled joint-success wage weakly implements `(true, true)`
  within `[0, 2]`, and a task-asymmetric wage distinguishes `(true, false)` from `(false, true)`.
-/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.ContractTheory.HiddenAction

namespace MathEconLibExamples.ContractTheory.HiddenAction

/-! ## Shared binary building blocks -/

/-- The weight `1 / 4` in `[0, 1]`. -/
def quarter : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩

/-- The weight `1 / 2` in `[0, 1]`. -/
def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The weight `3 / 4` in `[0, 1]`. -/
def threeQuarters : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩

/-- The Bernoulli distribution on `Bool` placing mass `p` on `true` and `1 - p` on `false`. -/
def bernoulliBool (p : unitInterval) : FinDist Bool :=
  FinDist.mixture p (FinDist.pure true) (FinDist.pure false)

private lemma bernoulliBool_pmf_true (p : unitInterval) :
    (bernoulliBool p).pmf true = (p : ℝ) := by
  rw [bernoulliBool, FinDist.mixture_pmf, FinDist.pure_pmf, FinDist.pure_pmf]
  simp

private lemma bernoulliBool_pmf_false (p : unitInterval) :
    (bernoulliBool p).pmf false = 1 - (p : ℝ) := by
  rw [bernoulliBool, FinDist.mixture_pmf, FinDist.pure_pmf, FinDist.pure_pmf]
  simp

private lemma bernoulliBool_expect (p : unitInterval) (f : Bool → ℝ) :
    (bernoulliBool p).expect f = (p : ℝ) * f true + (1 - (p : ℝ)) * f false := by
  simp [bernoulliBool, FinDist.expect_mixture, FinDist.expect_pure]

/-- A binary-outcome wage paying `wFail` on `false` (failure) and `wSucc` on `true` (success). -/
def twoOutcomeWage (wFail wSucc : ℝ) : Bool → ℝ :=
  fun o ↦ if o then wSucc else wFail

/-! ## Two-action, two-outcome model -/

/-- Outcome laws for high (`true`, success probability `3/4`) and low (`false`, `1/4`) effort. -/
def twoActionLaw : Bool → FinDist Bool
  | true => bernoulliBool threeQuarters
  | false => bernoulliBool quarter

/-- Effort costs: `1/2` for high effort (`true`) and `0` for low effort (`false`). -/
def twoActionCost : Bool → ℝ
  | true => 1 / 2
  | false => 0

/-- Principal gross return: `4` on success (`true`) and `0` on failure (`false`). -/
def twoActionReturn : Bool → ℝ
  | true => 4
  | false => 0

private lemma agentUtility_twoAction_true (wFail wSucc : ℝ) :
    agentUtility twoActionLaw id twoActionCost (twoOutcomeWage wFail wSucc) true =
      (3 / 4 : ℝ) * wSucc + (1 / 4 : ℝ) * wFail - 1 / 2 := by
  simp only [agentUtility, twoActionLaw, twoActionCost, Function.id_comp, bernoulliBool_expect,
    threeQuarters, twoOutcomeWage, ↓reduceIte, Bool.false_eq_true]
  ring

private lemma agentUtility_twoAction_false (wFail wSucc : ℝ) :
    agentUtility twoActionLaw id twoActionCost (twoOutcomeWage wFail wSucc) false =
      (1 / 4 : ℝ) * wSucc + (3 / 4 : ℝ) * wFail := by
  simp only [agentUtility, twoActionLaw, twoActionCost, Function.id_comp, bernoulliBool_expect,
    quarter, twoOutcomeWage, ↓reduceIte, Bool.false_eq_true]
  ring

/-! ### High-effort IC without participation: `(0, 3/2)` -/

/-- Wage schedule `(0, 3/2)` paying `0` on failure and `3/2` on success. -/
def wageICOnly : Bool → ℝ := twoOutcomeWage 0 (3 / 2)

/-- Under `(0, 3/2)`, high effort yields `5/8` and low effort yields `3/8`, so high effort is IC. -/
theorem effortIC_wageICOnly :
    EffortIC twoActionLaw id twoActionCost wageICOnly true := by
  rw [effortIC_iff]
  intro a
  cases a <;>
    simp only [wageICOnly, agentUtility_twoAction_true, agentUtility_twoAction_false] <;>
    norm_num

/-- Under `(0, 3/2)`, high-effort utility `5/8` lies below the reservation level `3/4`. -/
theorem not_participates_wageICOnly :
    ¬ Participates twoActionLaw id twoActionCost (3 / 4) wageICOnly true := by
  rw [Participates, wageICOnly, agentUtility_twoAction_true]
  norm_num

/-- Wage `(0, 3/2)` satisfies limited liability. -/
theorem limitedLiability_wageICOnly : LimitedLiability wageICOnly := by
  intro o; cases o <;> simp only [wageICOnly, twoOutcomeWage, ↓reduceIte, Bool.false_eq_true] <;>
    norm_num

/-- Wage `(0, 3/2)` satisfies the transfer cap `B = 2`. -/
theorem transferCap_wageICOnly : TransferCap 2 wageICOnly := by
  intro o; cases o <;> simp only [wageICOnly, twoOutcomeWage, ↓reduceIte, Bool.false_eq_true] <;>
    norm_num

/-! ### Participation without high-effort IC: `(3/2, 3/2)` -/

/-- Constant wage schedule `(3/2, 3/2)`. -/
def wageParticipatesOnly : Bool → ℝ := twoOutcomeWage (3 / 2) (3 / 2)

/-- Under `(3/2, 3/2)`, high effort gives utility `1 ≥ 3/4`, so participation holds. -/
theorem participates_wageParticipatesOnly :
    Participates twoActionLaw id twoActionCost (3 / 4) wageParticipatesOnly true := by
  rw [Participates, wageParticipatesOnly, agentUtility_twoAction_true]
  norm_num

/-- Under `(3/2, 3/2)`, low effort yields `3/2 > 1`, so high-effort IC fails. -/
theorem not_effortIC_wageParticipatesOnly :
    ¬ EffortIC twoActionLaw id twoActionCost wageParticipatesOnly true := by
  rw [effortIC_iff]
  intro h
  have hlow := h false
  rw [wageParticipatesOnly, agentUtility_twoAction_true, agentUtility_twoAction_false] at hlow
  norm_num at hlow

/-- Constant wage `(3/2, 3/2)` satisfies limited liability. -/
theorem limitedLiability_wageParticipatesOnly : LimitedLiability wageParticipatesOnly := by
  intro o; cases o <;>
    simp only [wageParticipatesOnly, twoOutcomeWage, ↓reduceIte, Bool.false_eq_true] <;> norm_num

/-- Constant wage `(3/2, 3/2)` satisfies the transfer cap `B = 2`. -/
theorem transferCap_wageParticipatesOnly : TransferCap 2 wageParticipatesOnly := by
  intro o; cases o <;>
    simp only [wageParticipatesOnly, twoOutcomeWage, ↓reduceIte, Bool.false_eq_true] <;> norm_num

/-! ### Effort tie at the reservation level: `(1/2, 3/2)` -/

/-- Wage schedule `(1/2, 3/2)` paying `1/2` on failure and `3/2` on success. -/
def wageTie : Bool → ℝ := twoOutcomeWage (1 / 2) (3 / 2)

/-- Under `(1/2, 3/2)`, both efforts achieve exact reservation utility `3/4`. -/
theorem agentUtility_wageTie_eq_reservation :
    agentUtility twoActionLaw id twoActionCost wageTie true = 3 / 4 ∧
      agentUtility twoActionLaw id twoActionCost wageTie false = 3 / 4 := by
  rw [wageTie, agentUtility_twoAction_true, agentUtility_twoAction_false]
  constructor <;> norm_num

/-- Weak IC holds for high effort at `(1/2, 3/2)` despite the tie with low effort. -/
theorem effortIC_wageTie_true :
    EffortIC twoActionLaw id twoActionCost wageTie true := by
  rw [effortIC_iff]
  intro a
  rcases agentUtility_wageTie_eq_reservation with ⟨hH, hL⟩
  cases a <;> simp [hH, hL]

/-- Weak IC also holds for low effort at `(1/2, 3/2)`, confirming ties are permitted. -/
theorem effortIC_wageTie_false :
    EffortIC twoActionLaw id twoActionCost wageTie false := by
  rw [effortIC_iff]
  intro a
  rcases agentUtility_wageTie_eq_reservation with ⟨hH, hL⟩
  cases a <;> simp [hH, hL]

/-- Participation binds at the reservation utility `3/4` for `(1/2, 3/2)`. -/
theorem participates_wageTie :
    Participates twoActionLaw id twoActionCost (3 / 4) wageTie true := by
  rw [Participates, agentUtility_wageTie_eq_reservation.1]

/-- Wage `(1/2, 3/2)` satisfies limited liability. -/
theorem limitedLiability_wageTie : LimitedLiability wageTie := by
  intro o; cases o <;> simp only [wageTie, twoOutcomeWage, ↓reduceIte, Bool.false_eq_true] <;>
    norm_num

/-- Wage `(1/2, 3/2)` satisfies the transfer cap `B = 2`. -/
theorem transferCap_wageTie : TransferCap 2 wageTie := by
  intro o; cases o <;> simp only [wageTie, twoOutcomeWage, ↓reduceIte, Bool.false_eq_true] <;>
    norm_num

/-- Risk-neutral principal payoff at `(1/2, 3/2)` decomposes via `FinDist.expect_sub` as
`3 - 5/4 = 7/4`. -/
theorem principalPayoff_wageTie :
    principalPayoff twoActionLaw twoActionReturn wageTie true = 7 / 4 := by
  rw [principalPayoff, FinDist.expect_sub]
  simp only [twoActionLaw, bernoulliBool_expect, threeQuarters, twoActionReturn, wageTie,
    twoOutcomeWage, ↓reduceIte, Bool.false_eq_true]
  norm_num

/-! ### Separating limited liability and the transfer cap -/

/-- Wage schedule `(-1/2, 3/2)` violating limited liability while staying below `B = 2`. -/
def wageNegativeFailure : Bool → ℝ := twoOutcomeWage (-1 / 2) (3 / 2)

/-- Wage `(-1/2, 3/2)` violates limited liability on failure. -/
theorem not_limitedLiability_wageNegativeFailure : ¬ LimitedLiability wageNegativeFailure := by
  intro h
  have h0 := h false
  simp only [wageNegativeFailure, twoOutcomeWage, Bool.false_eq_true, ↓reduceIte] at h0
  norm_num at h0

/-- Wage `(-1/2, 3/2)` satisfies the transfer cap `B = 2`. -/
theorem transferCap_wageNegativeFailure : TransferCap 2 wageNegativeFailure := by
  intro o; cases o <;>
    simp only [wageNegativeFailure, twoOutcomeWage, ↓reduceIte, Bool.false_eq_true] <;> norm_num

/-- Wage schedule `(1/2, 5/2)` satisfying limited liability while exceeding `B = 2`. -/
def wageAboveCapSuccess : Bool → ℝ := twoOutcomeWage (1 / 2) (5 / 2)

/-- Wage `(1/2, 5/2)` satisfies limited liability. -/
theorem limitedLiability_wageAboveCapSuccess : LimitedLiability wageAboveCapSuccess := by
  intro o; cases o <;>
    simp only [wageAboveCapSuccess, twoOutcomeWage, ↓reduceIte, Bool.false_eq_true] <;> norm_num

/-- Wage `(1/2, 5/2)` violates the transfer cap `B = 2` on success. -/
theorem not_transferCap_wageAboveCapSuccess : ¬ TransferCap 2 wageAboveCapSuccess := by
  intro h
  have h1 := h true
  simp only [wageAboveCapSuccess, twoOutcomeWage, ↓reduceIte] at h1
  norm_num at h1

/-! ## Target-null deviation: `p_H = 1`, `p_L = 1/2` -/

/-- Boundary technology where high effort succeeds surely (`p_H = 1`) and low effort puts
positive probability `1/2` on the target-null failure outcome (`p_L = 1/2`). -/
def targetNullLaw : Bool → FinDist Bool
  | true => FinDist.pure true
  | false => bernoulliBool half

/-- Failure has probability zero under target high effort. -/
theorem targetNullLaw_true_false : (targetNullLaw true).pmf false = 0 := by
  simp [targetNullLaw]

/-- The low-effort deviation places positive mass `1/2` on the target-null failure outcome. -/
theorem targetNullLaw_false_false : 0 < (targetNullLaw false).pmf false := by
  rw [targetNullLaw, bernoulliBool_pmf_false]
  norm_num [half]

private lemma agentUtility_targetNull_true (wFail wSucc : ℝ) :
    agentUtility targetNullLaw id twoActionCost (twoOutcomeWage wFail wSucc) true =
      wSucc - 1 / 2 := by
  simp [agentUtility, targetNullLaw, twoActionCost, FinDist.expect_pure, twoOutcomeWage]

private lemma agentUtility_targetNull_false (wFail wSucc : ℝ) :
    agentUtility targetNullLaw id twoActionCost (twoOutcomeWage wFail wSucc) false =
      (1 / 2 : ℝ) * wSucc + (1 / 2 : ℝ) * wFail := by
  simp only [agentUtility, targetNullLaw, twoActionCost, Function.id_comp, bernoulliBool_expect,
    half, twoOutcomeWage, ↓reduceIte, Bool.false_eq_true]
  ring

/-- Wage `(-1, 5/4)` imposing a negative penalty on the target-null outcome `false`. -/
def wageTargetNullNeg : Bool → ℝ := twoOutcomeWage (-1) (5 / 4)

/-- The off-support penalty `-1` deters low effort (`1/8 ≤ 3/4`) and meets reservation utility. -/
theorem effortIC_and_participates_wageTargetNullNeg :
    EffortIC targetNullLaw id twoActionCost wageTargetNullNeg true ∧
      Participates targetNullLaw id twoActionCost (3 / 4) wageTargetNullNeg true := by
  refine ⟨?_, ?_⟩
  · rw [effortIC_iff]
    intro a
    cases a <;>
      simp only [wageTargetNullNeg, agentUtility_targetNull_true, agentUtility_targetNull_false] <;>
      norm_num
  · rw [Participates, wageTargetNullNeg, agentUtility_targetNull_true]
    norm_num

/-- Wage `(-1, 5/4)` is nonnegative on the support of target high effort, yet fails pointwise
limited liability because the deviation `false` reaches the negative-wage failure outcome. -/
theorem wageTargetNullNeg_support_vs_limitedLiability :
    (∀ o ∈ (targetNullLaw true).support, 0 ≤ wageTargetNullNeg o) ∧
      ¬ LimitedLiability wageTargetNullNeg := by
  refine ⟨?_, ?_⟩
  · intro o ho
    rw [targetNullLaw, FinDist.support_pure, Finset.mem_singleton] at ho
    subst ho
    simp only [wageTargetNullNeg, twoOutcomeWage, ↓reduceIte]
    norm_num
  · intro h
    have h0 := h false
    simp only [wageTargetNullNeg, twoOutcomeWage, Bool.false_eq_true, ↓reduceIte] at h0
    norm_num at h0

/-- Wage `(3, 5/4)` exceeding the cap `B = 2` only on the target-null outcome `false`. -/
def wageTargetNullOverCap : Bool → ℝ := twoOutcomeWage 3 (5 / 4)

/-- Wage `(3, 5/4)` satisfies `t ≤ 2` on the target support, yet fails pointwise `TransferCap 2`
and breaks high-effort IC because the deviation `false` reaches the target-null outcome. -/
theorem wageTargetNullOverCap_support_vs_cap_and_ic :
    (∀ o ∈ (targetNullLaw true).support, wageTargetNullOverCap o ≤ 2) ∧
      ¬ TransferCap 2 wageTargetNullOverCap ∧
      ¬ EffortIC targetNullLaw id twoActionCost wageTargetNullOverCap true := by
  refine ⟨?_, ?_, ?_⟩
  · intro o ho
    rw [targetNullLaw, FinDist.support_pure, Finset.mem_singleton] at ho
    subst ho
    simp only [wageTargetNullOverCap, twoOutcomeWage, ↓reduceIte]
    norm_num
  · intro h
    have h0 := h false
    simp only [wageTargetNullOverCap, twoOutcomeWage, Bool.false_eq_true, ↓reduceIte] at h0
    norm_num at h0
  · rw [effortIC_iff]
    intro h
    have hlow := h false
    rw [wageTargetNullOverCap, agentUtility_targetNull_true, agentUtility_targetNull_false] at hlow
    norm_num at hlow

/-! ## Two-labeled-task client (`Fin 2 → Bool`, `FinDist.productD`) -/

/-- Build a two-task profile `Fin 2 → Bool` from its task-0 and task-1 components. -/
def taskPair (b₀ b₁ : Bool) : Fin 2 → Bool
  | 0 => b₀
  | 1 => b₁

private lemma taskPair_zero (b₀ b₁ : Bool) : taskPair b₀ b₁ 0 = b₀ := rfl
private lemma taskPair_one (b₀ b₁ : Bool) : taskPair b₀ b₁ 1 = b₁ := rfl

private lemma taskPair_eta (v : Fin 2 → Bool) : taskPair (v 0) (v 1) = v := by
  funext i
  fin_cases i <;> rfl

/-- Independent two-task outcome distribution built with `FinDist.productD`: each task succeeds
with probability `3/4` when worked (`true`) and `1/4` when shirked (`false`). -/
def twoTaskLaw (a : Fin 2 → Bool) : FinDist (Fin 2 → Bool) :=
  FinDist.productD (fun i ↦ twoActionLaw (a i))

/-- Additive two-task effort cost: `1/2` per active task. -/
def twoTaskCost (a : Fin 2 → Bool) : ℝ :=
  ∑ i : Fin 2, twoActionCost (a i)

/-- A wage paid on one outcome pair factors into the two marginal outcome probabilities. -/
private lemma twoTaskLaw_expect_taskOutcomes (a : Fin 2 → Bool) (b c : Bool) :
    (twoTaskLaw a).expect (fun o ↦ if o 0 = b ∧ o 1 = c then (2 : ℝ) else 0) =
      2 * (twoActionLaw (a 0)).pmf b * (twoActionLaw (a 1)).pmf c := by
  let f (i : Fin 2) (r : Bool) : ℝ := if r = taskPair b c i then 1 else 0
  have hpay : (fun o : Fin 2 → Bool ↦ if o 0 = b ∧ o 1 = c then (2 : ℝ) else 0) =
      (2 : ℝ) • (fun o : Fin 2 → Bool ↦ ∏ i, f i (o i)) := by
    funext o
    by_cases h₀ : o 0 = b <;> by_cases h₁ : o 1 = c <;>
      simp [Fin.prod_univ_two, f, taskPair_zero, taskPair_one, h₀, h₁, Pi.smul_apply, smul_eq_mul]
  have hmean (i : Fin 2) :
      (twoActionLaw (a i)).expect (f i) = (twoActionLaw (a i)).pmf (taskPair b c i) := by
    simp [FinDist.expect_eq_sum, f, smul_eq_mul, mul_ite]
  rw [hpay, twoTaskLaw, FinDist.expect_smul, FinDist.expect_productD_prod]
  simp_rw [hmean]
  simp [Fin.prod_univ_two, taskPair_zero, taskPair_one, smul_eq_mul, mul_assoc]

private lemma twoActionLaw_pmf_eval (a o : Bool) :
    (twoActionLaw a).pmf o =
      match a, o with
      | true, true => 3 / 4
      | true, false => 1 / 4
      | false, true => 1 / 4
      | false, false => 3 / 4 := by
  cases a <;> cases o
  · rw [twoActionLaw, bernoulliBool_pmf_false]; norm_num [quarter]
  · rw [twoActionLaw, bernoulliBool_pmf_true]; norm_num [quarter]
  · rw [twoActionLaw, bernoulliBool_pmf_false]; norm_num [threeQuarters]
  · rw [twoActionLaw, bernoulliBool_pmf_true]; norm_num [threeQuarters]

/-- Bundled joint-success wage: pays `2` iff both labeled tasks succeed. -/
def jointSuccessWage (o : Fin 2 → Bool) : ℝ :=
  if o 0 && o 1 then 2 else 0

private lemma expect_jointSuccessWage (a : Fin 2 → Bool) :
    (twoTaskLaw a).expect jointSuccessWage =
      2 * (twoActionLaw (a 0)).pmf true * (twoActionLaw (a 1)).pmf true := by
  change (twoTaskLaw a).expect (fun o ↦ if o 0 && o 1 then 2 else 0) = _
  simpa only [Bool.and_eq_true] using twoTaskLaw_expect_taskOutcomes a true true

/-- Under `jointSuccessWage`, full effort `(true, true)` yields utility `1/8`, tying
`(false, false)` and strictly beating both single-task deviations (`-1/8`). -/
theorem effortIC_jointSuccessWage :
    EffortIC twoTaskLaw id twoTaskCost jointSuccessWage (taskPair true true) := by
  rw [effortIC_iff]
  intro a
  rw [← taskPair_eta a]
  cases a 0 <;> cases a 1 <;>
    simp only [agentUtility, Function.id_comp, expect_jointSuccessWage, twoTaskCost,
      Fin.sum_univ_two, taskPair_zero, taskPair_one, twoActionCost, twoActionLaw_pmf_eval] <;>
    norm_num

/-- Under `jointSuccessWage`, full effort meets zero outside utility and satisfies both bounds. -/
theorem feasible_jointSuccessWage :
    Participates twoTaskLaw id twoTaskCost 0 jointSuccessWage (taskPair true true) ∧
      LimitedLiability jointSuccessWage ∧ TransferCap 2 jointSuccessWage := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Participates, agentUtility, Function.id_comp, expect_jointSuccessWage, twoTaskCost,
      Fin.sum_univ_two, taskPair_zero, taskPair_one, twoActionCost, twoActionLaw_pmf_eval]
    norm_num
  · intro o; unfold jointSuccessWage; split_ifs <;> norm_num
  · intro o; unfold jointSuccessWage; split_ifs <;> norm_num

/-- Task-asymmetric wage: pays `2` iff task 0 succeeds and task 1 fails, distinguishing
`(true, false)` from `(false, true)`. -/
def asymmetricTaskWage (o : Fin 2 → Bool) : ℝ :=
  if o 0 && !o 1 then 2 else 0

private lemma expect_asymmetricTaskWage (a : Fin 2 → Bool) :
    (twoTaskLaw a).expect asymmetricTaskWage =
      2 * (twoActionLaw (a 0)).pmf true * (twoActionLaw (a 1)).pmf false := by
  change (twoTaskLaw a).expect (fun o ↦ if o 0 && !o 1 then 2 else 0) = _
  simpa only [Bool.and_eq_true, Bool.not_eq_true_eq_eq_false] using
    twoTaskLaw_expect_taskOutcomes a true false

/-- The asymmetric wage treats `(true, false)` and `(false, true)` differently. -/
theorem asymmetricTaskWage_distinguishes :
    asymmetricTaskWage (taskPair true false) ≠ asymmetricTaskWage (taskPair false true) := by
  simp [asymmetricTaskWage, taskPair_zero, taskPair_one]

/-- Under `asymmetricTaskWage`, exerting effort on task 0 only (`(true, false)`) is IC (utility
`5/8`), whereas swapping to `(false, true)` is not IC (utility `-3/8`). -/
theorem effortIC_asymmetricTaskWage :
    EffortIC twoTaskLaw id twoTaskCost asymmetricTaskWage (taskPair true false) ∧
      ¬ EffortIC twoTaskLaw id twoTaskCost asymmetricTaskWage (taskPair false true) := by
  refine ⟨?_, ?_⟩
  · rw [effortIC_iff]
    intro a
    rw [← taskPair_eta a]
    cases a 0 <;> cases a 1 <;>
      simp only [agentUtility, Function.id_comp, expect_asymmetricTaskWage, twoTaskCost,
        Fin.sum_univ_two, taskPair_zero, taskPair_one, twoActionCost, twoActionLaw_pmf_eval] <;>
      norm_num
  · rw [effortIC_iff]
    intro h
    have hdev := h (taskPair true false)
    simp only [agentUtility, Function.id_comp, expect_asymmetricTaskWage, twoTaskCost,
      Fin.sum_univ_two, taskPair_zero, taskPair_one, twoActionCost, twoActionLaw_pmf_eval] at hdev
    norm_num at hdev

end MathEconLibExamples.ContractTheory.HiddenAction
