/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Competition.PigouGroves
import Mathlib.Tactic.NormNum

/-!
# Two-firm emissions allocation and an own-report rebate failure

Each firm has a known damage share one half. A high-type firm's private benefit is twice
emission up to one unit, constant thereafter; a low type has zero private benefit.
At the supporting price one, the high firm emits one unit and the low firm emits zero.
The binary feasible outcome set includes both firms' choices. Opponent welfare maximization
in the removal market holds the removed firm's emissions at zero.

The native Pigou-to-Clarke bridge proves truthfulness. The exact pivot charge for the
single high report is one half. Paying a rebate of two to a high report makes a low firm
strictly prefer to lie (payoff one rather than zero) and creates a deficit.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Competition.PigouGroves

open MathEconLib.Mechanism MathEconLib.Competition.PigouGroves
open MathEconLib.Mechanism.DirectMechanism.Quasilinear

/-- The reported productive value, saturating at one unit. -/
def benefit (_ : Bool) (t : Bool) (x : ℝ) : ℝ := if t then 2 * min x 1 else 0

/-- Both firms bear half the environmental damage. -/
def shares (_ : Bool) : ℝ := 1 / 2

/-- At unit marginal damage each high type emits one unit and each low type emits zero. -/
def rule (r : Bool → Bool) (i : Bool) : ℝ := if r i then 1 else 0

/-- The removal outcome leaves the other firm's action fixed and prohibits the removed firm
from emitting. -/
def removal (i : Bool) (r : Bool → Bool) (j : Bool) : ℝ :=
  if j = i then 0 else rule r j

/-- The common finite menu of binary emissions profiles. -/
def feasible : Set (Bool → ℝ) := {e | ∀ i, e i = 0 ∨ e i = 1}

/-- Removal market: zero emission by the removed firm and binary emissions elsewhere. -/
def removalMarket (i : Bool) : Set (Bool → ℝ) := {e | e i = 0 ∧ e ∈ feasible}

/-- Each unit of emissions causes one unit of damage. -/
def E : QuasilinearEnvironment Bool (fun _ ↦ Bool) (Bool → ℝ) :=
  environment benefit id shares

/-- The native Clarke mechanism for the two-firm allocation. -/
def pivot : DirectMechanism Bool (fun _ ↦ Bool) (Bool → ℝ) :=
  clarkePivot E rule removal

theorem shares_sum : ∑ i, shares i = 1 := by
  norm_num [shares, Fintype.sum_bool]

theorem rule_mem (r : Bool → Bool) : rule r ∈ feasible := by
  intro i
  cases h : r i <;> simp [rule, h]

theorem feasible_nonneg : feasible ⊆ MathEconLib.Competition.Pigou.feasibleProfiles Bool := by
  intro e he i
  rcases he i with h | h <;> norm_num [h]

/-- The native Pigou response hypothesis is verified for every report, on the full
nonnegative action interval (not merely the binary menu). -/
theorem taxResponse (r : Bool → Bool) :
    (reportedProblem benefit id r).IsTaxResponse 1 (rule r) := by
  rw [MathEconLib.Competition.Pigou.Problem.isTaxResponse_iff]
  intro i
  cases hi : r i
  · refine ⟨by simp [rule, hi], ?_⟩
    intro x hx
    have hx' : 0 ≤ x := hx
    simpa [reportedProblem, benefit, rule, hi] using hx'
  · refine ⟨by simp [rule, hi], ?_⟩
    intro x hx
    suffices h : 2 * min x 1 - x ≤ 1 by
      norm_num [reportedProblem, benefit, rule, hi] at h ⊢
      exact h
    rcases le_total x 1 with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      linarith

theorem charge_support (r : Bool → Bool) :
    (reportedProblem benefit id r).SupportsDamageAt 1 (∑ i, rule r i) := by
  rw [MathEconLib.Competition.Pigou.Problem.supportsDamageAt_iff]
  intro x _
  simp [reportedProblem]

theorem removal_mem (i : Bool) (r : Bool → Bool) : removal i r ∈ removalMarket i := by
  refine ⟨by simp [removal], ?_⟩
  intro j
  by_cases hj : j = i
  · simp [removal, hj]
  · cases h : r j <;> simp [removal, hj, rule, h]

/-- The proposed removal outcome really attains the maximum of opponents' welfare
on its fixed binary removal market. -/
theorem removal_max (i : Bool) (r : Bool → Bool) :
    removal i r ∈ MathEconLib.Choice.maximizers
      (Preferences.Preference.ofUtility (E.welfareExcl i r)) (removalMarket i) := by
  refine ⟨removal_mem i r, ?_⟩
  intro e he
  change E.welfareExcl i r e ≤ E.welfareExcl i r (removal i r)
  rw [E, welfareExcl_eq benefit id shares shares_sum, welfareExcl_eq benefit id shares shares_sum]
  cases i
  · have he0 := he.1
    rcases he.2 true with he1 | he1 <;> cases hr : r true <;>
      norm_num [Fintype.univ_bool, Fintype.sum_bool, benefit, shares, removal, rule, he0, he1, hr]
  · have he1 := he.1
    rcases he.2 false with he0 | he0 <;> cases hr : r false <;>
      norm_num [Fintype.univ_bool, Fintype.sum_bool, benefit, shares, removal, rule, he0, he1, hr]

/-- The physical Pigouvian allocation is implemented truthfully by the actual Clarke pivot. -/
theorem pivot_isDSIC : DirectMechanism.IsDSIC E pivot := by
  exact isDSIC_pivot_of_taxResponse benefit id shares rule removal shares_sum feasible removalMarket
    feasible_nonneg rule_mem (fun _ ↦ 1) taxResponse charge_support removal_max

/-- A single high report by firm false. -/
def highReport (i : Bool) : Bool := !i

/-- Both firms truthfully report low. -/
def lowReport (_ : Bool) : Bool := false

theorem payment_damage (i : Bool) (r : Bool → Bool) :
    pivot.payment i r = (1 - shares i) *
      ((∑ j, rule r j) - ∑ j, removal i r j) :=
  payment_eq_damage_of_fixed_opponents benefit id shares rule removal shares_sum i r
    (fun j hj ↦ by simp [removal, hj])

/-- The high firm pays exactly its external half of incremental damage; the other pays zero. -/
theorem pivot_charges :
    pivot.payment false highReport = 1 / 2 ∧ pivot.payment true highReport = 0 ∧
      pivot.revenue highReport = 1 / 2 := by
  have h0 : pivot.payment false highReport = 1 / 2 := by
    rw [payment_damage]
    norm_num [shares, rule, removal, highReport, Fintype.sum_bool]
  have h1 : pivot.payment true highReport = 0 := by
    rw [payment_damage]
    norm_num [shares, rule, removal, highReport, Fintype.sum_bool]
  refine ⟨h0, h1, ?_⟩
  rw [revenue_eq_sum_payment, Fintype.sum_bool, h0, h1, zero_add]

/-- A rebate paid for reporting high, not for verifiable exogenous eligibility. -/
def rebate (i : Bool) (r : Bool → Bool) : ℝ := if r i then 2 else 0

/-- Same efficient rule, but a report-dependent rebate shifts the Groves offset. -/
def rebated : DirectMechanism Bool (fun _ ↦ Bool) (Bool → ℝ) :=
  groves E rule (fun i r ↦ E.welfareExcl i r (removal i r) - rebate i r)

theorem rebated_payment (i : Bool) (r : Bool → Bool) :
    rebated.payment i r = pivot.payment i r - rebate i r :=
  payment_rebate benefit id shares rule removal rebate i r

/-- A genuinely low firm earns one by reporting high instead of zero from truthfulness. -/
theorem rebate_profitable :
    E.utility rebated false lowReport highReport = 1 ∧
      E.utility rebated false lowReport lowReport = 0 := by
  have h0 : pivot.payment false lowReport = 0 := by
    rw [payment_damage]
    norm_num [shares, rule, removal, lowReport, Fintype.sum_bool]
  constructor
  · rw [QuasilinearEnvironment.utility_eq_value_sub_payment, rebated_payment, pivot_charges.1]
    norm_num [E, environment, benefit, shares, lowReport, highReport, rebate, rebated, groves, rule,
      Fintype.sum_bool]
  · rw [QuasilinearEnvironment.utility_eq_value_sub_payment, rebated_payment, h0]
    norm_num [E, environment, benefit, shares, lowReport, rebate, rebated, groves, rule,
      Fintype.sum_bool]

/-- The report-dependent rebate breaks dominant-strategy truthfulness. -/
theorem rebate_not_isDSIC : ¬ DirectMechanism.IsDSIC E rebated := by
  intro h
  have hle := h false lowReport highReport
  have hu : Function.update highReport false (lowReport false) = lowReport := by
    funext i
    cases i <;> simp [lowReport, highReport]
  rw [hu, rebate_profitable.1, rebate_profitable.2] at hle
  norm_num at hle

/-- The truthful efficient mechanism's positive revenue is reversed into an exact deficit. -/
theorem rebate_deficit : rebated.revenue highReport = -(3 / 2) := by
  change (groves (environment benefit id shares) rule
    (fun i r ↦ (environment benefit id shares).welfareExcl i r (removal i r) -
      rebate i r)).revenue highReport = _
  rw [revenue_rebate]
  change pivot.revenue highReport - ∑ i, rebate i highReport = _
  rw [pivot_charges.2.2]
  norm_num [Fintype.sum_bool, rebate, highReport]

end MathEconLib.Examples.Competition.PigouGroves
