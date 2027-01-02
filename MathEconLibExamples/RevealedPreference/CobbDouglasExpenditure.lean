/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.RevealedPreference.UnitExpenditure
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases

/-!
# Equal-share Cobb–Douglas demand from unit expenditure

At strictly positive prices, `e(p) = sqrt(p₀ p₁)` and `bᵢ(p) = 1 / (2 pᵢ)`.
Thus demand at income `m > 0` buys `m / (2 pᵢ)` units of each good. The expenditure
normalization corresponds to utility `2 sqrt(x₀ x₁)`: one utility unit costs one
at prices `(1, 1)`. Rescaling utility to `sqrt(x₀ x₁)` would multiply unit
expenditure by two and leave income demand unchanged.

The derivative, supporting inequality, adding up, and positivity are proved
for these explicit functions, then passed to the generic unit-expenditure bridge.
-/

@[expose] public section

noncomputable section

namespace MathEconLibExamples.RevealedPreference.CobbDouglasExpenditure

open Set MathEconLib MathEconLib.RevealedPreference

/-- Strictly positive two-good prices. -/
def priceDomain : Set (Bundle 2) := {p | ∀ i, 0 < p i}

/-- Equal-share normalized unit expenditure. -/
def unitExpenditure (p : Bundle 2) : ℝ := Real.sqrt (p 0 * p 1)

/-- Unit-income demand allocates half of income to each good. -/
def unitDemand (p : Bundle 2) : Bundle 2 := fun i ↦ 1 / (2 * p i)

/-- Marshallian demand at income `m`. -/
def demand (p : Bundle 2) (m : ℝ) : Bundle 2 := m • unitDemand p

@[simp] theorem demand_apply (p : Bundle 2) (m : ℝ) (i : Fin 2) :
    demand p m i = m / (2 * p i) := by
  simp [demand, unitDemand, div_eq_mul_inv]

theorem isOpen_priceDomain : IsOpen priceDomain := by
  have h : IsOpen (⋂ i : Fin 2, {p : Bundle 2 | 0 < p i}) :=
    isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
  simpa only [priceDomain, Set.ofPred_forall] using h

theorem unitExpenditure_pos {p : Bundle 2} (hp : p ∈ priceDomain) :
    0 < unitExpenditure p := Real.sqrt_pos.2 (mul_pos (hp 0) (hp 1))

/-- Reference prices `(1, 1)` fix the utility scale. -/
@[simp] theorem unitExpenditure_one : unitExpenditure (fun _ ↦ 1) = 1 := by
  norm_num [unitExpenditure]

theorem unitDemand_pos {p : Bundle 2} (hp : p ∈ priceDomain) (i : Fin 2) :
    0 < unitDemand p i := by
  exact div_pos zero_lt_one (mul_pos (by norm_num) (hp i))

theorem unitDemand_adding_up {p : Bundle 2} (hp : p ∈ priceDomain) :
    dot p (unitDemand p) = 1 := by
  simp only [dot, dotProduct, Fin.sum_univ_two, unitDemand]
  field_simp [(hp 0).ne', (hp 1).ne']
  ring

/-- Positive income purchases a strictly positive quantity of each good. -/
theorem demand_pos {p : Bundle 2} (hp : p ∈ priceDomain)
    {m : ℝ} (hm : 0 < m) (i : Fin 2) : 0 < demand p m i :=
  mul_pos hm (unitDemand_pos hp i)

/-- Equal expenditure shares exhaust income. -/
theorem demand_adding_up {p : Bundle 2} (hp : p ∈ priceDomain) (m : ℝ) :
    dot p (demand p m) = m := by
  change dot p (m • unitDemand p) = m
  rw [dot, dotProduct_smul]
  change m * dot p (unitDemand p) = m
  rw [unitDemand_adding_up hp, mul_one]

/-- The arithmetic–geometric mean inequality supplies global expenditure support. -/
theorem unitExpenditure_support {p q : Bundle 2}
    (hp : p ∈ priceDomain) (hq : q ∈ priceDomain) :
    unitExpenditure q ≤ unitExpenditure p * dot q (unitDemand p) := by
  have hp0 := hp 0
  have hp1 := hp 1
  have hq0 := hq 0
  have hq1 := hq 1
  have he := unitExpenditure_pos hp
  have hesq : unitExpenditure p ^ 2 = p 0 * p 1 :=
    Real.sq_sqrt (mul_pos hp0 hp1).le
  simp only [dot, dotProduct, Fin.sum_univ_two, unitDemand]
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · rw [mul_pow, hesq]
    field_simp
    nlinarith [sq_nonneg (p 1 * q 0 - p 0 * q 1)]

/-- Shephard's derivative: the gradient is expenditure times unit-income demand. -/
theorem unitExpenditure_hasFDerivAt {p : Bundle 2} (hp : p ∈ priceDomain) :
    HasFDerivAt unitExpenditure (bundleCost (unitExpenditure p • unitDemand p)) p := by
  have hp0 := hp 0
  have hp1 := hp 1
  have he := unitExpenditure_pos hp
  have hesq : unitExpenditure p ^ 2 = p 0 * p 1 :=
    Real.sq_sqrt (mul_pos hp0 hp1).le
  have h := ((hasFDerivAt_apply (𝕜 := ℝ) 0 p).mul
    (hasFDerivAt_apply (𝕜 := ℝ) 1 p)).sqrt (mul_pos hp0 hp1).ne'
  change HasFDerivAt (fun p : Bundle 2 ↦ Real.sqrt (p 0 * p 1)) _ p
  convert h using 1
  ext v
  simp only [bundleCost_apply, dot, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
    smul_eq_mul, unitDemand, smul_apply,
    add_apply, ContinuousLinearMap.proj_apply]
  change v 0 * (unitExpenditure p * (1 / (2 * p 0))) +
      v 1 * (unitExpenditure p * (1 / (2 * p 1))) =
    (1 / (2 * unitExpenditure p)) * (p 0 * v 1 + p 1 * v 0)
  field_simp
  rw [hesq]
  ring

/-- The supplied expenditure function rationalizes exactly the equal-share demand
at every positive price and positive income. -/
theorem demand_unique (p : priceDomain) (m : ℝ) (hm : 0 < m) :
    Choice.maximizers
      (Preferences.Preference.ofUtility (unitExpenditureUtility priceDomain unitExpenditure))
      {y | Nonnegative y ∧ dot p y ≤ m} = {demand p m} := by
  exact maximizers_unitExpenditureUtility
    isOpen_priceDomain (fun _ hp ↦ hp) (fun _ hp ↦ unitExpenditure_pos hp)
    (fun _ hp ↦ unitExpenditure_hasFDerivAt hp)
    (fun _ hp _ hq ↦ unitExpenditure_support hp hq)
    (fun _ hp ↦ unitDemand_adding_up hp)
    (fun _ hp i ↦ (unitDemand_pos hp i).le) p m hm

/-- The same equal-share demand is uniquely rationalized when the utility's
price envelope uses only strictly positive prices summing to one. -/
theorem demand_unique_normalized (p : normalizedPriceDomain 2) (m : ℝ) (hm : 0 < m) :
    Choice.maximizers
      (Preferences.Preference.ofUtility
        (unitExpenditureUtility (normalizedPriceDomain 2) unitExpenditure))
      {y | Nonnegative y ∧ dot p y ≤ m} = {demand p m} := by
  apply maximizers_unitExpenditureUtility_normalized
    (fun _ hp ↦ unitExpenditure_pos hp.1) _
    (fun _ hp _ hq ↦ unitExpenditure_support hp.1 hq.1)
    (fun _ hp ↦ unitDemand_adding_up hp.1)
    (fun _ hp i ↦ (unitDemand_pos hp.1 i).le) p m hm
  intro q hq i
  exact ((unitExpenditure_hasFDerivAt hq.1).comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const (0 : ℝ) q).add
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1 - q))) (by simp)).differentiableAt

/-- At equal normalized prices, each good receives `m` units. -/
theorem demand_equal_normalized (m : ℝ) (hm : 0 < m) :
    Choice.maximizers
      (Preferences.Preference.ofUtility
        (unitExpenditureUtility (normalizedPriceDomain 2) unitExpenditure))
      {y | Nonnegative y ∧ dot (fun _ ↦ (1 / 2 : ℝ)) y ≤ m} = {fun _ ↦ m} := by
  have hp : (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∈ normalizedPriceDomain 2 := by
    constructor
    · intro i; norm_num
    · norm_num [Fin.sum_univ_two]
  have hd : demand (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) m = fun _ ↦ m := by
    ext i
    simp only [demand_apply]
    norm_num
  simpa only [hd] using demand_unique_normalized ⟨_, hp⟩ m hm

end MathEconLibExamples.RevealedPreference.CobbDouglasExpenditure
