/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar, Bo Cowgill
-/
module

public import MathEconLib.GeneralEquilibrium.PureExchange

import MathEconLib.RevealedPreference.UnitExpenditure
import Mathlib.Tactic.FinCases

/-!
# Pure exchange with linear preferences and demand ties

Two households each own one unit of each of two goods and rank bundles by the sum of their
coordinates. The primitive-preference existence theorem supplies a Walrasian equilibrium
with positive normalized prices, exhausted unit incomes, and two units cleared per good.
All continuity, ordinary convexity, and strong monotonicity assumptions are proved here.

At equal prices, `(2, 0)` and `(0, 2)` are distinct, indifferent full-budget maximizers.
Thus the same model exercises nonunique demand; no strict convexity or demand selection is used.
-/

@[expose] public section

open scoped BigOperators Topology
open MathEconLib.Preferences MathEconLib.RevealedPreference

namespace MathEconLib.GeneralEquilibrium.PureExchange.Examples.Linear

/-- Both goods contribute equally to the household's ranking. -/
noncomputable def sumPreference : CompletePreference (Orthant 2) :=
  CompletePreference.ofUtility (fun x => dot 1 x.val)

@[simp]
theorem sumPreference_le (x y : Orthant 2) :
    sumPreference.le x y ↔ dot 1 x.val ≤ dot 1 y.val := Iff.rfl

/-- Separate contour continuity, ordinary convexity, and strong monotonicity hold. -/
theorem sumPreference_regularity : PreferenceRegularity sumPreference where
  closed_upper := by
    intro x
    change IsClosed {y : Orthant 2 | dot 1 x.val ≤ dot 1 y.val}
    exact isClosed_le continuous_const
      ((continuous_dot (1 : Bundle 2)).comp continuous_subtype_val)
  closed_lower := by
    intro x
    change IsClosed {y : Orthant 2 | dot 1 y.val ≤ dot 1 x.val}
    exact isClosed_le ((continuous_dot (1 : Bundle 2)).comp continuous_subtype_val)
      continuous_const
  convex_upper := by
    intro x y hy z hz a b ha hb hab
    obtain ⟨hyn, hxy⟩ := hy
    obtain ⟨hzn, hxz⟩ := hz
    refine ⟨fun k => add_nonneg (mul_nonneg ha (hyn k)) (mul_nonneg hb (hzn k)), ?_⟩
    change dot (1 : Bundle 2) x.val ≤ dot 1 (a • y + b • z)
    rw [dot_add_smul]
    calc
      dot (1 : Bundle 2) x.val = a * dot 1 x.val + b * dot 1 x.val := by
        rw [← add_mul, hab, one_mul]
      _ ≤ a * dot 1 y + b * dot 1 z :=
        add_le_add (mul_le_mul_of_nonneg_left hxy ha) (mul_le_mul_of_nonneg_left hxz hb)
  strong_mono := by
    intro x y hxy
    change dot (1 : Bundle 2) x.val ≤ dot 1 y.val ∧ ¬ dot 1 y.val ≤ dot 1 x.val
    have h := dot_strictlyIncreasing_of_pos (p := (1 : Bundle 2)) (fun k => by norm_num)
      (strictDominates_iff_lt.mpr hxy)
    exact ⟨h.le, not_le_of_gt h⟩

/-- Each household owns one unit of each good. -/
def endowment : Fin 2 → Bundle 2 := fun _ => 1

theorem endowment_pos : ∀ i k, 0 < endowment i k := by
  intro i k
  norm_num [endowment]

/-- A checked application of the primitive-preference theorem, including the
concrete budget and resource consequences for this economy. -/
theorem exists_equilibrium :
    ∃ (p : Bundle 2) (x : Fin 2 → Orthant 2),
      IsWalrasianEquilibrium endowment (fun _ => sumPreference) p x ∧
      (∑ k, p k) = 1 ∧
      (∀ k, 0 < p k) ∧
      (∀ i, dot p (x i).val = 1) ∧
      (∀ k, ∑ i, (x i).val k = 2) := by
  obtain ⟨p, x, hEq, hnorm, hpos, hbudget⟩ :=
    exists_walrasianEquilibrium (by norm_num : 0 < 2) endowment (fun _ => sumPreference)
      endowment_pos (fun _ => sumPreference_regularity)
  have hwealth : ∀ i, dot p (endowment i) = 1 := by
    intro i
    simpa [endowment, dot, dotProduct] using hnorm
  refine ⟨p, x, hEq, hnorm, hpos, fun i => (hbudget i).trans (hwealth i), ?_⟩
  intro k
  have hk := congrFun hEq.clearing k
  simpa [endowment, Finset.sum_apply, Fin.sum_univ_succ] using hk

/-- Equal positive normalized prices. -/
noncomputable def halfPrice : Bundle 2 := ![1 / 2, 1 / 2]

/-- A household spends all income on the first good. -/
def leftChoice : Orthant 2 := ⟨![2, 0], by intro k; fin_cases k <;> norm_num⟩

/-- A household spends all income on the second good. -/
def rightChoice : Orthant 2 := ⟨![0, 2], by intro k; fin_cases k <;> norm_num⟩

theorem halfPrice_normalized_positive :
    Nonnegative halfPrice ∧ (∑ k, halfPrice k) = 1 ∧ ∀ k, 0 < halfPrice k := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> norm_num [halfPrice]
  · norm_num [halfPrice, Fin.sum_univ_succ]
  · intro k
    fin_cases k <;> norm_num [halfPrice]

private def positivePrices : Set (Bundle 2) := {p | ∀ i, 0 < p i}

private noncomputable def linearUnitExpenditure (p : Bundle 2) : ℝ := min (p 0) (p 1)

private theorem halfPrice_mem_positivePrices : halfPrice ∈ positivePrices :=
  halfPrice_normalized_positive.2.2

private theorem positivePrices_nonnegative (p : Bundle 2) (hp : p ∈ positivePrices) :
    Nonnegative p := fun i ↦ (hp i).le

private theorem linearUnitExpenditure_pos (p : Bundle 2) (hp : p ∈ positivePrices) :
    0 < linearUnitExpenditure p := lt_min (hp 0) (hp 1)

private theorem linearUnitExpenditure_halfPrice : linearUnitExpenditure halfPrice = 1 / 2 := by
  norm_num [linearUnitExpenditure, halfPrice]

private theorem dot_halfPrice (y : Bundle 2) : dot halfPrice y = (y 0 + y 1) / 2 := by
  simp [dot, dotProduct, Fin.sum_univ_two, halfPrice]
  ring

private theorem sum_mul_linearUnitExpenditure_le_dot (p y : Bundle 2) (hy : Nonnegative y) :
    (y 0 + y 1) * linearUnitExpenditure p ≤ dot p y := by
  rw [add_mul]
  simpa only [linearUnitExpenditure, dot, dotProduct, Fin.sum_univ_two, mul_comm (p 0),
    mul_comm (p 1)] using
    add_le_add (mul_le_mul_of_nonneg_left (min_le_left (p 0) (p 1)) (hy 0))
      (mul_le_mul_of_nonneg_left (min_le_right (p 0) (p 1)) (hy 1))

private theorem linearUnitExpenditureUtility_eq {y : Bundle 2} (hy : Nonnegative y) :
    unitExpenditureUtility positivePrices linearUnitExpenditure y = y 0 + y 1 := by
  apply le_antisymm
  · calc
      _ ≤ dot halfPrice y / linearUnitExpenditure halfPrice :=
        unitExpenditureUtility_le_of_nonneg_prices positivePrices_nonnegative
          linearUnitExpenditure_pos halfPrice_mem_positivePrices hy
      _ = y 0 + y 1 := by
        rw [dot_halfPrice, linearUnitExpenditure_halfPrice]
        ring
  · exact (le_unitExpenditureUtility_iff positivePrices_nonnegative linearUnitExpenditure_pos
      ⟨halfPrice, halfPrice_mem_positivePrices⟩ hy).mpr
        (fun p _ ↦ sum_mul_linearUnitExpenditure_le_dot p y hy)

private theorem mem_unitExpenditureSupports_halfPrice_iff {y : Bundle 2} :
    y ∈ unitExpenditureSupports positivePrices linearUnitExpenditure halfPrice ↔
      Nonnegative y ∧ y 0 + y 1 = 1 := by
  constructor
  · rintro ⟨hy, _, hcost⟩
    rw [dot_halfPrice, linearUnitExpenditure_halfPrice] at hcost
    exact ⟨hy, by linarith⟩
  · rintro ⟨hy, hsum⟩
    refine ⟨hy, fun p _ ↦ ?_, ?_⟩
    · simpa only [hsum, one_mul] using sum_mul_linearUnitExpenditure_le_dot p y hy
    · rw [dot_halfPrice, linearUnitExpenditure_halfPrice, hsum]

/-- At equal half-unit prices and unit income, demand is the entire nonnegative line segment
of bundles whose two quantities sum to two. -/
theorem mem_demand_halfPrice_iff (x : Orthant 2) :
    x ∈ demand sumPreference (1 : Bundle 2) halfPrice ↔ x.val 0 + x.val 1 = 2 := by
  have hpref : sumPreference.toPreference =
      (Preference.ofUtility (unitExpenditureUtility positivePrices linearUnitExpenditure)).comap
        Subtype.val := by
    apply Preference.ext
    intro y z
    change dot (1 : Bundle 2) y.val ≤ dot 1 z.val ↔
      unitExpenditureUtility positivePrices linearUnitExpenditure y.val ≤
        unitExpenditureUtility positivePrices linearUnitExpenditure z.val
    rw [linearUnitExpenditureUtility_eq y.property, linearUnitExpenditureUtility_eq z.property]
    simp [dot, dotProduct, Fin.sum_univ_two]
  have hwealth : dot halfPrice (1 : Bundle 2) = 1 := by
    rw [dot_halfPrice]
    norm_num
  have hbudget : Subtype.val '' budgetSet (1 : Bundle 2) halfPrice =
      nonnegativeBudget halfPrice 1 := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      change dot halfPrice z.val ≤ dot halfPrice (1 : Bundle 2) at hz
      exact ⟨z.property, by simpa only [hwealth] using hz⟩
    · intro hy
      refine ⟨⟨y, hy.1⟩, ?_, rfl⟩
      change dot halfPrice y ≤ dot halfPrice (1 : Bundle 2)
      simpa only [hwealth] using hy.2
  have hs : (unitExpenditureSupports positivePrices linearUnitExpenditure halfPrice).Nonempty := by
    refine ⟨![1, 0], mem_unitExpenditureSupports_halfPrice_iff.mpr ⟨?_, by norm_num⟩⟩
    intro i
    fin_cases i <;> norm_num
  have hmax := maximizers_unitExpenditureUtility_eq_image_supports positivePrices_nonnegative
    linearUnitExpenditure_pos halfPrice_mem_positivePrices hs (by norm_num : (0 : ℝ) < 1)
  have hscale : (1 : ℝ) / linearUnitExpenditure halfPrice = 2 := by
    norm_num [linearUnitExpenditure_halfPrice]
  unfold demand
  rw [hpref, Choice.mem_maximizers_comap_iff, hbudget, hmax, hscale]
  constructor
  · rintro ⟨_, y, hy, hxy⟩
    have hsum := (mem_unitExpenditureSupports_halfPrice_iff.mp hy).2
    rw [← hxy]
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  · intro hx
    refine ⟨?_, ⟨(1 / 2 : ℝ) • x.val, ?_, ?_⟩⟩
    · change dot halfPrice x.val ≤ dot halfPrice (1 : Bundle 2)
      rw [hwealth, dot_halfPrice, hx]
      norm_num
    · apply mem_unitExpenditureSupports_halfPrice_iff.mpr
      refine ⟨fun i ↦ mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (x.property i), ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith
    · change (2 : ℝ) • ((1 / 2 : ℝ) • x.val) = x.val
      rw [smul_smul]
      norm_num

/-- Two distinct, indifferent choices belong to the canonical full-budget demand. -/
theorem distinct_tied_demand :
    leftChoice ≠ rightChoice ∧
      leftChoice ∈ demand sumPreference (1 : Bundle 2) halfPrice ∧
      rightChoice ∈ demand sumPreference (1 : Bundle 2) halfPrice ∧
      sumPreference.le leftChoice rightChoice ∧ sumPreference.le rightChoice leftChoice := by
  have hl : leftChoice ∈ demand sumPreference (1 : Bundle 2) halfPrice := by
    exact (mem_demand_halfPrice_iff leftChoice).mpr (by norm_num [leftChoice])
  have hr : rightChoice ∈ demand sumPreference (1 : Bundle 2) halfPrice := by
    exact (mem_demand_halfPrice_iff rightChoice).mpr (by norm_num [rightChoice])
  refine ⟨?_, hl, hr, Choice.indifferent_of_mem_maximizers sumPreference.toPreference hl hr⟩
  intro h
  have hc := congrArg (fun x : Orthant 2 => x.val 0) h
  norm_num [leftChoice, rightChoice] at hc

/-- Demand is genuinely multivalued in this ordinary-convex-preference example. -/
theorem demand_not_subsingleton : ¬ (demand sumPreference (1 : Bundle 2) halfPrice).Subsingleton :=
  fun h => distinct_tied_demand.1 (h distinct_tied_demand.2.1 distinct_tied_demand.2.2.1)

end MathEconLib.GeneralEquilibrium.PureExchange.Examples.Linear
