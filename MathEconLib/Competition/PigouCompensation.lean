/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Competition.Pigou
public import MathEconLib.Welfare.Choice
public import MathEconLib.Welfare.Representation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Protected welfare floors under Pigouvian externalities

Assign shares of total damage to the affected accounts, in a common cardinal
money unit. Shares summing to one conserve native Pigou welfare. Transfers
are frictionless, signed, unrestricted between accounts, and balanced in
aggregate. The gross transfer budget limits the total amount received,
rather than the net (always zero) transfer.

The exact financing test separates resource feasibility of every protected
floor from the gross compensation capacity needed to reach it. This is
neither ordinal Rawlsian welfare nor a claim that tax receipts themselves
automatically finance the required transfers.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset

namespace MathEconLib.Competition.Pigou.Compensation

variable {I : Type*} [Fintype I]

/-- Total individual deficits relative to a protected payoff floor. -/
def shortfall (u floor : I → ℝ) : ℝ :=
  ∑ i, max 0 (floor i - u i)

/-- Total individual disposable surplus above the protected floor. -/
def surplus (u floor : I → ℝ) : ℝ :=
  ∑ i, max 0 (u i - floor i)

/-- Gross receipts (which equal gross payments for a balanced transfer). -/
def gross (t : I → ℝ) : ℝ :=
  ∑ i, max 0 (t i)

/-- The transfer balances, meets every floor, and respects the gross financing limit. -/
def Financed (u floor : I → ℝ) (B : ℝ) (t : I → ℝ) : Prop :=
  (∑ i, t i) = 0 ∧ (∀ i, floor i ≤ u i + t i) ∧ gross t ≤ B

/-- Shortfalls less surplus equal the aggregate resource deficiency. -/
theorem gap_identity (u floor : I → ℝ) :
    shortfall u floor - surplus u floor = (∑ i, floor i) - ∑ i, u i := by
  rw [shortfall, surplus, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases le_total (floor i) (u i) with h | h
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]
    ring

/-- Every floor-satisfying transfer must cover all individual deficits. -/
theorem shortfall_le_gross {u floor t : I → ℝ} (h : ∀ i, floor i ≤ u i + t i) :
    shortfall u floor ≤ gross t := by
  exact sum_le_sum fun i _ => max_le_max le_rfl (by linarith [h i])

/-- Exact compensated feasibility. The aggregate floor must be affordable
and the gross receipt budget must cover the entire individual shortfall.
Sufficiency pays each deficit and finances it proportionally from surplus,
including the case of zero surplus. -/
theorem financed_iff (u floor : I → ℝ) (B : ℝ) :
    (∃ t, Financed u floor B t) ↔
      shortfall u floor ≤ B ∧ (∑ i, floor i) ≤ ∑ i, u i := by
  constructor
  · rintro ⟨t, hbal, hfloor, hbudget⟩
    refine ⟨(shortfall_le_gross hfloor).trans hbudget, ?_⟩
    calc
      _ ≤ ∑ i, (u i + t i) := sum_le_sum fun i _ => hfloor i
      _ = _ := by rw [sum_add_distrib, hbal, add_zero]
  · rintro ⟨hB, htotal⟩
    let d (i : I) := max 0 (floor i - u i)
    let s (i : I) := max 0 (u i - floor i)
    have hd (i : I) : 0 ≤ d i := le_max_left _ _
    have hs (i : I) : 0 ≤ s i := le_max_left _ _
    have hD : 0 ≤ shortfall u floor := sum_nonneg fun i _ => hd i
    have hS : 0 ≤ surplus u floor := sum_nonneg fun i _ => hs i
    have hDS : shortfall u floor ≤ surplus u floor := by
      linarith [gap_identity u floor]
    have haccount (i : I) : u i + d i - s i = floor i := by
      dsimp [d, s]
      rcases le_total (floor i) (u i) with h | h
      · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]
        ring
      · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]
        ring
    by_cases hz : surplus u floor = 0
    · have hd0 : shortfall u floor = 0 := le_antisymm (hDS.trans_eq hz) hD
      refine ⟨d, hd0, fun i => ?_, ?_⟩
      · linarith [haccount i, hs i]
      · calc
          gross d = shortfall u floor := sum_congr rfl fun i _ => max_eq_right (hd i)
          _ ≤ B := hB
    · have hp : 0 < surplus u floor := lt_of_le_of_ne hS (Ne.symm hz)
      let k := shortfall u floor / surplus u floor
      have hk0 : 0 ≤ k := div_nonneg hD hS
      have hk1 : k ≤ 1 := (div_le_one hp).2 hDS
      let t (i : I) := d i - k * s i
      refine ⟨t, ?_, fun i => ?_, ?_⟩
      · change (∑ i, (d i - k * s i)) = 0
        rw [sum_sub_distrib, ← mul_sum, show (∑ i, d i) = shortfall u floor from rfl,
          show (∑ i, s i) = surplus u floor from rfl]
        change shortfall u floor - (shortfall u floor / surplus u floor) * surplus u floor = 0
        rw [div_mul_cancel₀ _ hz, sub_self]
      · change floor i ≤ u i + (d i - k * s i)
        linarith [haccount i, mul_le_of_le_one_left (hs i) hk1]
      · calc
          gross t ≤ shortfall u floor :=
            sum_le_sum fun i _ => max_le (hd i) (sub_le_self _ (mul_nonneg hk0 (hs i)))
          _ ≤ B := hB

/-- When the floors are collectively affordable, the exact minimum gross
transfer is attained, not only bounded below. -/
theorem minimum_gross (u floor : I → ℝ) (h : (∑ i, floor i) ≤ ∑ i, u i) :
    ∃ t, Financed u floor (shortfall u floor) t ∧ gross t = shortfall u floor := by
  obtain ⟨t, ht⟩ := (financed_iff u floor (shortfall u floor)).2 ⟨le_rfl, h⟩
  exact ⟨t, ht, le_antisymm ht.2.2 (shortfall_le_gross ht.2.1)⟩

/-- A firm's private benefit minus its assigned share of aggregate damage. -/
def account (P : Problem I) (share e : I → ℝ) (i : I) : ℝ :=
  P.benefit i (e i) - share i * P.damage (∑ j, e j)

/-- Damage accounted exactly once recovers the native Pigou welfare. -/
theorem account_total (P : Problem I) (share e : I → ℝ) (hshare : (∑ i, share i) = 1) :
    (∑ i, account P share e i) = P.welfare e := by
  unfold account Problem.welfare SupportingPrice.Problem.welfare
    SupportingPrice.Problem.totalBenefit SupportingPrice.Problem.aggregate
  rw [sum_sub_distrib, ← sum_mul, hshare, one_mul]
  simp [Problem.toProblem]

/-- Exact gross financing threshold for a protected payoff floor in the native
Pigou model. The floor sum is compared with welfare, not tax revenue. -/
theorem compensated_floor_iff (P : Problem I) (share e floor : I → ℝ) (B : ℝ)
    (hshare : (∑ i, share i) = 1) :
    (∃ t, Financed (account P share e) floor B t) ↔
      shortfall (account P share e) floor ≤ B ∧ (∑ i, floor i) ≤ P.welfare e := by
  rw [financed_iff, account_total P share e hshare]

/-- A common protected minimum is attainable under gross compensation exactly
when total welfare covers the minimum for all accounts and the deficit budget
covers the individual shortfalls. -/
theorem common_floor_iff (P : Problem I) (share e : I → ℝ) (B m : ℝ)
    (hshare : (∑ i, share i) = 1) :
    (∃ t, Financed (account P share e) (fun _ => m) B t) ↔
      shortfall (account P share e) (fun _ => m) ≤ B ∧
        (Fintype.card I : ℝ) * m ≤ P.welfare e := by
  rw [compensated_floor_iff P share e _ B hshare]
  simp

/-- Choosing each protected floor from the baseline profile gives the exact
no-harm criterion. Both aggregate welfare and gross compensation matter. -/
theorem no_harm_iff (P : Problem I) (share e base : I → ℝ) (B : ℝ)
    (hshare : (∑ i, share i) = 1) :
    (∃ t, Financed (account P share e) (account P share base) B t) ↔
      shortfall (account P share e) (account P share base) ≤ B ∧
        P.welfare base ≤ P.welfare e := by
  rw [compensated_floor_iff P share e _ B hshare, account_total P share base hshare]

/-- Native preferences over emissions and received transfer, in the common
cardinal account unit. -/
def preferences (P : Problem I) (share : I → ℝ) :
    I → MathEconLib.Preferences.Preference ((I → ℝ) × (I → ℝ)) :=
  fun i => MathEconLib.Preferences.Preference.ofUtility
    (fun x => account P share x.1 i + x.2 i)

/-- A balanced no-harm compensation of a strict native welfare gain is a
strict Pareto improvement in the library's ordinal comparison. -/
theorem pareto_of_no_harm (P : Problem I) (share base e t : I → ℝ) (B : ℝ)
    (hshare : (∑ i, share i) = 1)
    (h : Financed (account P share e) (account P share base) B t)
    (hw : P.welfare base < P.welfare e) :
    MathEconLib.Welfare.ParetoImprovement (preferences P share) (base, 0) (e, t) := by
  have hsum : (∑ i, account P share base i) < ∑ i, (account P share e i + t i) := by
    rw [sum_add_distrib, h.1, add_zero, account_total P share base hshare,
      account_total P share e hshare]
    exact hw
  refine ⟨(MathEconLib.Welfare.unanimousPreference_le_iff _ _ _).2 (fun i => ?_), ?_⟩
  · change account P share base i + 0 ≤ account P share e i + t i
    simpa only [add_zero] using h.2.1 i
  · have hex : ∃ i, account P share base i < account P share e i + t i := by
      by_contra! hn
      exact (not_le_of_gt hsum) (sum_le_sum fun i _ => hn i)
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, ?_⟩
    rw [preferences, MathEconLib.Preferences.Preference.ofUtility_lt_iff]
    change account P share base i + (0 : ℝ) < account P share e i + t i
    simpa only [add_zero] using hi

/-- A supported native Pigouvian tax-response optimum can be retained with
the protected floors exactly when the compensation threshold is met. -/
theorem tax_response_floor_iff (P : Problem I) (share e floor : I → ℝ) (B τ : ℝ)
    (hshare : (∑ i, share i) = 1) (hresponse : P.IsTaxResponse τ e)
    (hsupport : P.SupportsDamageAt τ (∑ i, e i)) :
    (∃ t, Financed (account P share e) floor B t ∧ e ∈ P.welfareMaximizers) ↔
      shortfall (account P share e) floor ≤ B ∧ (∑ i, floor i) ≤ P.welfare e := by
  have hopt := Problem.mem_welfareMaximizers_of_isTaxResponse hresponse hsupport
  rw [← compensated_floor_iff P share e floor B hshare]
  exact exists_congr fun _ => and_iff_left hopt

/-- Physical menu members that satisfy the native nonnegative emissions
constraint and permit a floor-respecting balanced transfer. -/
def financedPolicies {X : Type*} (P : Problem I) (share floor : I → ℝ) (B : ℝ)
    (e : X → I → ℝ) (F : Set X) : Set X :=
  {x | x ∈ F ∧ e x ∈ feasibleProfiles I ∧ ∃ t, Financed (account P share (e x)) floor B t}

/-- Test a menu policy without optimizing over continuous transfer variables. -/
theorem mem_financedPolicies_iff {X : Type*} (P : Problem I) (share floor : I → ℝ) (B : ℝ)
    (e : X → I → ℝ) (F : Set X) (x : X) (hshare : (∑ i, share i) = 1) :
    x ∈ financedPolicies P share floor B e F ↔
      x ∈ F ∧ e x ∈ feasibleProfiles I ∧
      shortfall (account P share (e x)) floor ≤ B ∧ (∑ i, floor i) ≤ P.welfare (e x) := by
  unfold financedPolicies
  rw [Set.mem_ofPred_eq, compensated_floor_iff P share (e x) floor B hshare]

/-- On a finite nonempty compensated menu an aggregate-welfare optimum
and a floor-respecting transfer are attained together. -/
theorem exists_best_financed {X : Type*} (P : Problem I) (share floor : I → ℝ) (B : ℝ)
    (e : X → I → ℝ) (F : Set X) (hF : F.Finite)
    (hne : (financedPolicies P share floor B e F).Nonempty) :
    ∃ x t, x ∈ F ∧ e x ∈ feasibleProfiles I ∧ Financed (account P share (e x)) floor B t ∧
      ∀ y ∈ financedPolicies P share floor B e F, P.welfare (e y) ≤ P.welfare (e x) := by
  have hf : (financedPolicies P share floor B e F).Finite :=
    hF.subset fun _ hx => hx.1
  obtain ⟨x, hx⟩ := MathEconLib.Choice.maximizers_nonempty_of_finite
    (MathEconLib.Preferences.CompletePreference.ofUtility (fun x => P.welfare (e x))) hf hne
  obtain ⟨hmem, hmax⟩ := (MathEconLib.Choice.mem_maximizers
    (MathEconLib.Preferences.Preference.ofUtility (fun x => P.welfare (e x)))).1 hx
  obtain ⟨hF', he, t, ht⟩ := hmem
  exact ⟨x, t, hF', he, ht, fun y hy => hmax y hy⟩

end MathEconLib.Competition.Pigou.Compensation
