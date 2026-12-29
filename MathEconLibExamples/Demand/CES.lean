/-
Copyright (c) 2026 Feng Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Feng Lin
-/
module

public import MathEconLib.Demand.CES.Cost
public import MathEconLib.Demand.CES.Finite
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# CES demand of households and firms

* A household that buys an import and a local good: `import_and_local_demand`,
  `import_price_index`, and `cheaper_import`.
* Zero weights and essential goods: `zero_weight_demand` and `essential_good`.
* A variety that is liked more, or a city with more varieties: `taste_weight_demand`,
  `city_mass_demand`, `city_mass_price_index`, and `city_mass_total_sales`. The two cases have the
  same total sales and different spending per variety.
* A continuum of goods on `[0, 1]`: `continuum_price_index` and `continuum_demand`.
* A firm that uses capital and labor: `capital_labor_unit_cost`, `capital_labor_inputs`, and
  `capital_labor_numbers`.
-/

@[expose] public section

open MeasureTheory MathEconLib.Choice MathEconLib.Preferences MathEconLib.Demand
open scoped ENNReal NNReal

namespace MathEconLib.Examples.Demand.CES

/-- A household has a budget of `3 / 7`, `σ = 2`, and unit weights. The import costs two and the
local good costs one. It buys `1 / 14` of the import and `2 / 7` of the local good, so it spends
`1 / 7` and `2 / 7`. Good 0 is the import. -/
theorem import_and_local_demand :
    maximizers (Preference.ofUtility fun q : Fin 2 → ℝ =>
        (∑ i, (1 : ℝ) ^ (1 / (2 : ℝ)) * q i ^ (((2 : ℝ) - 1) / 2)) ^ ((2 : ℝ) / (2 - 1)))
        {q | (∀ i, 0 ≤ q i) ∧ ∑ i, ![(2 : ℝ), 1] i * q i ≤ 3 / 7} = {![1 / 14, 2 / 7]} := by
  rw [maximizers_cesSum_finite (b := fun _ => 1) (by norm_num) (by norm_num)
    (fun _ => zero_le_one) ⟨0, one_pos⟩ (by intro i; fin_cases i <;> norm_num)]
  congr 1
  funext i
  rw [Fin.sum_univ_two]
  have h1 : (1 : ℝ) - 2 = ((-1 : ℤ) : ℝ) := by norm_num
  have h2 : -(2 : ℝ) = ((-2 : ℤ) : ℝ) := by norm_num
  rw [h1, h2]
  simp only [Real.rpow_intCast]
  fin_cases i <;> norm_num

/-- With `σ > 1` and two goods, a good of weight zero is not bought, whatever its positive price.
The whole budget goes to the other good. -/
theorem zero_weight_demand {σ E : ℝ} (hσ : 1 < σ) (hE : 0 ≤ E) {p : Fin 2 → ℝ}
    (hp : ∀ i, 0 < p i) :
    maximizers (Preference.ofUtility fun q : Fin 2 → ℝ =>
        (∑ i, ![(0 : ℝ), 1] i ^ (1 / σ) * q i ^ ((σ - 1) / σ)) ^ (σ / (σ - 1)))
        {q | (∀ i, 0 ≤ q i) ∧ ∑ i, p i * q i ≤ E} = {![0, E / p 1]} := by
  rw [maximizers_cesSum_finite hσ hE (by intro i; fin_cases i <;> simp) ⟨1, by simp⟩ hp]
  congr 1
  funext i
  have hpow : p 1 ^ (1 - σ) = p 1 * p 1 ^ (-σ) := by
    rw [sub_eq_add_neg, Real.rpow_add (hp 1), Real.rpow_one]
  have h := (Real.rpow_pos_of_pos (hp 1) (-σ)).ne'
  have h1 := (hp 1).ne'
  fin_cases i
  · simp
  · simp only [Fin.sum_univ_two, hpow]
    simp
    field_simp

/-- Two cities make one variety each, and the variety of city 0 has weight two. Both prices are one,
`σ = 2`, and the budget is three. The household buys two units of the variety of city 0 and one unit
of the other. Every city has mass one here, so spending per variety and total sales are the same,
two and one. -/
theorem taste_weight_demand :
    maximizers (Preference.ofUtility (cesAggregator Measure.count 2 ![2, 1]))
        {q : Fin 2 → ℝ | (∀ i, 0 ≤ q i) ∧ ∑ i, (![1, 1] : Fin 2 → ℝ) i * q i ≤ 3} =
      {![2, 1]} := by
  rw [maximizers_cesAggregator_finite (by norm_num) (by norm_num) (by norm_num)
    (by intro i; fin_cases i <;> simp) ⟨0, by simp⟩ (by intro i; fin_cases i <;> simp)]
  congr 1
  funext i
  fin_cases i <;> norm_num [Fin.sum_univ_two]

/-- Two cities that each make identical varieties. City 0 has a mass two of them, and city 1 has a
mass one. -/
noncomputable abbrev cityMass : Measure (Fin 2) := (2 : ℝ≥0) • Measure.dirac 0 + Measure.dirac 1

/-- The masses of the two cities. -/
lemma cityMass_real (i : Fin 2) : cityMass.real {i} = ![2, 1] i := by
  fin_cases i <;> simp [cityMass, Measure.real]

private lemma integral_cityMass (f : Fin 2 → ℝ) : ∫ i, f i ∂cityMass = 2 * f 0 + f 1 := by
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two, cityMass_real, cityMass_real]
  simp

private lemma ae_cityMass_iff {f g : Fin 2 → ℝ} : f =ᵐ[cityMass] g ↔ f = g := by
  rw [Filter.EventuallyEq, ae_iff_of_countable, funext_iff]
  refine forall_congr' fun i => ⟨fun h => h ?_, fun h _ => h⟩
  fin_cases i <;> simp [cityMass]

/-- City 0 now has a mass two of varieties instead of one that is liked more. All weights are one,
and prices, `σ`, and the budget are as in `taste_weight_demand`. The household buys one unit of each
variety. Spending per variety is one in both cities. Total sales multiply it by the mass of the
city, so they are two and one. The budget limits the sum of total sales. -/
theorem city_mass_demand :
    maximizers (Preference.ofUtility (cesAggregator cityMass 2 fun _ => 1))
        {q : Fin 2 → ℝ | (∀ i, 0 ≤ q i) ∧
          ∑ i, cityMass.real {i} * ((![1, 1] : Fin 2 → ℝ) i * q i) ≤ 3} = {![1, 1]} := by
  have hp : ∀ i, 0 < (![1, 1] : Fin 2 → ℝ) i := by intro i; fin_cases i <;> simp
  have hM : ∫ i, (1 : ℝ) * (![1, 1] : Fin 2 → ℝ) i ^ ((1 : ℝ) - 2) ∂cityMass = 3 := by
    rw [integral_cityMass]; norm_num
  have hD : cesDemand cityMass 2 (fun _ => 1) ![1, 1] 3 = ![1, 1] := by
    funext i
    rw [cesDemand_eq (by norm_num) hp (by rw [hM]; norm_num), hM]
    fin_cases i <;> norm_num
  have key (q : Fin 2 → ℝ) (hq : ∀ i, 0 ≤ q i) :=
    mem_maximizers_cesAggregator_iff_ae_eq_cesDemand (μ := cityMass) (σ := 2) (E := 3)
      (b := fun _ => 1) (p := ![1, 1]) (q := q) (by norm_num) (by norm_num) (by norm_num)
      (fun _ => zero_le_one) hp Integrable.of_finite (by rw [hM]; norm_num) hq
  simp only [hD, ae_cityMass_iff, Integrable.of_finite, true_and,
    integral_fintype Integrable.of_finite, smul_eq_mul] at key
  ext q
  exact ⟨fun h => (key q h.1.1).1 h, fun h => (key q fun i => h ▸ (hp i).le).2 h⟩

/-- A mass two of varieties with unit weights gives the same price index as one variety of weight
two. The formula is meant for positive prices and for `σ > 0` with `σ ≠ 1`. -/
theorem city_mass_price_index (σ : ℝ) (p : Fin 2 → ℝ) :
    cesPriceIndex cityMass σ (fun _ => 1) p = cesPriceIndex Measure.count σ ![2, 1] p := by
  rw [cesPriceIndex, cesPriceIndex, integral_cityMass, integral_count, Fin.sum_univ_two]
  simp

/-- Total sales of each city are the same whether city 0 has a mass two of varieties with unit
weights, on the left, or one variety of weight two, on the right. On the left, `p i * cesDemand …`
is spending per variety, and the mass turns it into total sales. As in `city_mass_price_index`,
prices are meant to be positive, and `σ > 0` with `σ ≠ 1`.

The two must enter once, as a mass or as a weight. With both, it counts twice. In the example of
`city_mass_demand`, total sales would then be `12 / 5` and `3 / 5`, a ratio of four instead of
two. -/
theorem city_mass_total_sales (σ E : ℝ) (p : Fin 2 → ℝ) (i : Fin 2) :
    cityMass.real {i} * (p i * cesDemand cityMass σ (fun _ => 1) p E i) =
      p i * cesDemand Measure.count σ ![2, 1] p E i := by
  rw [cityMass_real, cesDemand, cesDemand, city_mass_price_index]
  ring

/-- Lebesgue measure on a continuum of goods indexed by `[0, 1]`. -/
noncomputable abbrev unitGoods : Measure (Set.Icc (0 : ℝ) 1) := Measure.comap Subtype.val volume

private lemma integral_unit_prices :
    ∫ i : Set.Icc (0 : ℝ) 1, (1 : ℝ) * (1 + (i : ℝ)) ^ ((1 : ℝ) - 2) ∂unitGoods = Real.log 2 := by
  have hterm : ∀ i : Set.Icc (0 : ℝ) 1,
      (1 : ℝ) * (1 + (i : ℝ)) ^ ((1 : ℝ) - 2) = (1 + (i : ℝ))⁻¹ := fun i => by
    rw [one_mul, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
  simp only [hterm]
  rw [integral_subtype_comap measurableSet_Icc (fun x : ℝ => (1 + x)⁻¹),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_left (fun x => x⁻¹) (1 : ℝ),
    integral_inv_of_pos (by norm_num) (by norm_num)]
  norm_num

/-- With goods on `[0, 1]`, prices `1 + i`, unit weights, and `σ = 2`, the price index is
`1 / log 2`. -/
theorem continuum_price_index :
    cesPriceIndex unitGoods 2 (fun _ => 1) (fun i : Set.Icc (0 : ℝ) 1 => 1 + (i : ℝ)) =
      1 / Real.log 2 := by
  rw [cesPriceIndex, integral_unit_prices, show (1 : ℝ) / (1 - 2) = -1 by norm_num,
    Real.rpow_neg_one, one_div]

/-- A continuum of goods on `[0, 1]` with prices `1 + i`, unit weights, and `σ = 2`. A plan is
optimal exactly when consumption is `E / ((1 + i) ^ 2 * log 2)` at almost every good. -/
theorem continuum_demand {E : ℝ} (hE : 0 ≤ E) {q : Set.Icc (0 : ℝ) 1 → ℝ} (hq : ∀ i, 0 ≤ q i) :
    q ∈ maximizers (Preference.ofUtility (cesAggregator unitGoods 2 fun _ => 1))
        {q' | (∀ i, 0 ≤ q' i) ∧
          Integrable (fun i : Set.Icc (0 : ℝ) 1 => (1 + (i : ℝ)) * q' i) unitGoods ∧
          ∫ i : Set.Icc (0 : ℝ) 1, (1 + (i : ℝ)) * q' i ∂unitGoods ≤ E} ↔
      q =ᵐ[unitGoods] fun i : Set.Icc (0 : ℝ) 1 => E / ((1 + (i : ℝ)) ^ 2 * Real.log 2) := by
  have hp : ∀ i : Set.Icc (0 : ℝ) 1, 0 < 1 + (i : ℝ) := fun i => by linarith [i.2.1]
  have hint := integral_unit_prices
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have key := mem_maximizers_cesAggregator_iff_ae_eq_cesDemand (μ := unitGoods) (σ := 2) (E := E)
    (by norm_num) (by norm_num) hE
    (fun _ => zero_le_one) hp
    (Integrable.of_integral_ne_zero (by rw [hint]; exact hlog.ne')) (by rw [hint]; exact hlog) hq
  have hD : cesDemand unitGoods 2 (fun _ => 1) (fun i : Set.Icc (0 : ℝ) 1 => 1 + (i : ℝ)) E =
      fun i : Set.Icc (0 : ℝ) 1 => E / ((1 + (i : ℝ)) ^ 2 * Real.log 2) := by
    funext i
    rw [cesDemand_eq (by norm_num) hp (by rw [hint]; exact hlog), hint,
      show -(2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    have := (hp i).ne'
    rw [zpow_neg]
    norm_cast
    field_simp
  rw [key, hD]

/-- With elasticity below one and two goods, the aggregator is zero without the first good when its
weight is positive, however much there is of the second. -/
theorem essential_good {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {b q : Fin 2 → ℝ} (hb : 0 < b 0)
    (hq : q 0 = 0) : cesAggregator Measure.count σ b q = 0 := by
  have h1 : ENNReal.ofReal (b 0) ^ (1 / σ) ≠ 0 := by
    rw [ENNReal.ofReal_rpow_of_pos hb]
    simpa using Real.rpow_pos_of_pos hb _
  rw [cesAggregator, lintegral_count, tsum_fintype, Fin.sum_univ_two, hq, ENNReal.ofReal_zero,
    ENNReal.zero_rpow_of_neg (div_neg_of_neg_of_pos (by linarith) hσ0), ENNReal.mul_top h1,
    top_add, ENNReal.top_rpow_of_neg (div_neg_of_pos_of_neg hσ0 (by linarith))]

/-- With `σ = 2`, unit weights, an import that costs `t`, and a local good that costs one, the price
index is `t / (1 + t)`. -/
theorem import_price_index {t : ℝ} (ht : 0 < t) :
    cesPriceIndex (Measure.count : Measure (Fin 2)) 2 (fun _ => 1) ![t, 1] = t / (1 + t) := by
  rw [cesPriceIndex, integral_count, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.one_rpow]
  rw [show (1 : ℝ) - 2 = -1 by norm_num, show (1 : ℝ) / -1 = -1 by norm_num, Real.rpow_neg_one,
    Real.rpow_neg_one]
  field_simp

/-- A household with a budget of `3 / 7`, `σ = 2`, and unit weights faces an import price of two.
The local good costs one before and after. If the import price falls to one, the least cost of its
old utility is `9 / 28`, a quarter less than its budget. -/
theorem cheaper_import :
    IsLeast ((fun q : Fin 2 → ℝ => ∫ i, (![1, 1] : Fin 2 → ℝ) i * q i ∂Measure.count) ''
        {q | (∀ i, 0 ≤ q i) ∧ Integrable (fun i => (![1, 1] : Fin 2 → ℝ) i * q i) Measure.count ∧
          cesAggregator Measure.count 2 (fun _ => 1)
            (cesDemand Measure.count 2 (fun _ => 1) ![2, 1] (3 / 7)) ≤
              cesAggregator Measure.count 2 (fun _ => 1) q}) (9 / 28) := by
  have hpos : ∀ p : Fin 2 → ℝ, (∀ i, 0 < p i) →
      0 < ∫ i, (1 : ℝ) * p i ^ ((1 : ℝ) - 2) ∂Measure.count := fun p hp => by
    rw [integral_count]
    exact Finset.sum_pos (fun i _ => by
      rw [one_mul]; exact Real.rpow_pos_of_pos (hp i) _) Finset.univ_nonempty
  have h2 : ∀ i : Fin 2, 0 < (![2, 1] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  have h1 : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  rw [cesAggregator_cesDemand (by norm_num) (by norm_num) (by norm_num) (fun _ => zero_le_one) h2
    Integrable.of_finite (hpos _ h2), import_price_index two_pos]
  have key := isLeast_cost_cesAggregator (μ := (Measure.count : Measure (Fin 2))) (σ := 2)
    (b := fun _ => 1) (p := ![1, 1]) (Q := 3 / 7 / (2 / (1 + 2))) (by norm_num) (by norm_num)
    (by norm_num) (fun _ => zero_le_one) h1 Integrable.of_finite (hpos _ h1)
  rw [import_price_index one_pos] at key
  convert key using 1
  norm_num

/-- A firm uses capital and labor at prices `r` and `w`, which are meant to be positive, with
elasticity of substitution one half and unit weights. Its unit cost is the square of `√r + √w`. At
`r = 1` and `w = 4` this is nine. -/
theorem capital_labor_unit_cost (r w : ℝ) :
    cesPriceIndex (Measure.count : Measure (Fin 2)) (1 / 2) (fun _ => 1) ![r, w] =
      (√r + √w) ^ 2 := by
  rw [cesPriceIndex, integral_count, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 : ℝ) / (1 / 2) = 2 by norm_num,
    Real.rpow_two, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]

/-- The same firm produces one unit at the lowest cost exactly with `1 + √w / √r` units of capital
and `1 + √r / √w` units of labor. At `r = 1` and `w = 4` these are `3` and `3 / 2`. -/
theorem capital_labor_inputs {r w : ℝ} (hr : 0 < r) (hw : 0 < w) {q : Fin 2 → ℝ}
    (hq : ∀ i, 0 ≤ q i) :
    ENNReal.ofReal 1 ≤ cesAggregator Measure.count (1 / 2) (fun _ => 1) q ∧
        IsMinOn (fun q' : Fin 2 → ℝ => ∫ i, (![r, w] : Fin 2 → ℝ) i * q' i ∂Measure.count)
          {q' | (∀ i, 0 ≤ q' i) ∧
            Integrable (fun i => (![r, w] : Fin 2 → ℝ) i * q' i) Measure.count ∧
            ENNReal.ofReal 1 ≤ cesAggregator Measure.count (1 / 2) (fun _ => 1) q'} q ↔
      q = ![1 + √w / √r, 1 + √r / √w] := by
  have hp : ∀ i : Fin 2, 0 < (![r, w] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> simp [hr, hw]
  have hP : 0 < ∫ i, (1 : ℝ) * (![r, w] : Fin 2 → ℝ) i ^ ((1 : ℝ) - 1 / 2) ∂Measure.count := by
    rw [integral_count]
    exact Finset.sum_pos (fun i _ => by
      rw [one_mul]; exact Real.rpow_pos_of_pos (hp i) _) Finset.univ_nonempty
  have hsr := Real.sqrt_pos.2 hr
  have hsw := Real.sqrt_pos.2 hw
  have hneg : ∀ z : ℝ, 0 < z → z ^ (-(1 / 2 : ℝ)) = (√z)⁻¹ := fun z hz => by
    rw [Real.rpow_neg hz.le, ← Real.sqrt_eq_rpow]
  rw [isMinOn_cost_cesAggregator_iff_ae_eq_cesDemand (by norm_num) (by norm_num) zero_le_one
    (fun _ => zero_le_one) hp Integrable.of_finite hP hq Integrable.of_finite,
    capital_labor_unit_cost]
  have hD : cesDemand (Measure.count : Measure (Fin 2)) (1 / 2) (fun _ => 1) ![r, w]
      (1 * (√r + √w) ^ 2) = ![1 + √w / √r, 1 + √r / √w] := by
    funext i
    rw [cesDemand_eq (by norm_num) hp hP, integral_count, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, hneg r hr]
      field_simp
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, hneg w hw]
      field_simp
      ring
  rw [hD, Filter.EventuallyEq, Measure.ae_count_iff, funext_iff]

/-- The numbers for `r = 1` and `w = 4`: a unit costs nine and uses three units of capital and one
and a half units of labor. -/
theorem capital_labor_numbers :
    (√1 + √4 : ℝ) ^ 2 = 9 ∧ (1 + √4 / √1 : ℝ) = 3 ∧ (1 + √1 / √4 : ℝ) = 3 / 2 := by
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4, Real.sqrt_one]
  norm_num

end MathEconLib.Examples.Demand.CES
