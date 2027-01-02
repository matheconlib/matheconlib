/-
Copyright (c) 2026 Feng Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Feng Lin
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# CES demand

Goods carry a measure `μ`, so finitely many goods and a continuum are both covered. The elasticity
of substitution is `σ > 0` with `σ ≠ 1`, weights `b i` are nonnegative, and prices `p i` are
positive. The CES aggregate of quantities `q` is
`(∫ b ^ (1 / σ) * q ^ ((σ - 1) / σ)) ^ (σ / (σ - 1))`. It is the utility of a household or the
output of a firm. The price index is `P = (∫ b * p ^ (1 - σ)) ^ (1 / (1 - σ))`, and demand with
budget `E` is `b i * (p i / P) ^ (-σ) * (E / P)`.

## Main definitions

* `cesAggregator`, `cesPriceIndex`, and `cesDemand`.

## Main results

* `mem_maximizers_cesAggregator_iff_ae_eq_cesDemand`: a nonnegative plan is a best affordable choice
  exactly when it equals CES demand at almost every good.
* `mul_cesDemand` and `integral_mul_cesDemand`: spending on each good, and total spending.
* `mem_maximizers_spending_iff`: the same result in terms of spending `X i = p i * q i`, with
  spending weights `w i = b i * p i ^ (1 - σ)` and exponent `ρ = (σ - 1) / σ`.

## Conventions

The aggregator takes values in `ℝ≥0∞`. When `σ < 1`, a zero quantity at positive weight gives an
infinite term, and the aggregator is zero if this happens on a set of positive measure. With real
powers, Lean would assign the term the value zero and drop the missing good. The theorems compare
plans with integrable spending, because Lean assigns zero to an integral that does not converge, and
a plan of infinite cost would look free.

The theorems assume that `∫ b * p ^ (1 - σ)` is finite and positive. They do not cover
Cobb-Douglas, `σ = 1`.

## References

Avinash K. Dixit and Joseph E. Stiglitz (1977), *Monopolistic Competition and Optimum Product
Diversity*, *American Economic Review* **67**(3), 297–308.
[JSTOR: 1831401](https://www.jstor.org/stable/1831401). Section I.A, equations (4) and (7), defines
the dual quantity and price indices and derives demand for finitely many goods with equal weights
and `0 < ρ < 1`. Here goods have weights and carry a measure, and `ρ` can be negative.

Kenneth J. Arrow, Hollis B. Chenery, Bagicha S. Minhas, and Robert M. Solow (1961),
*Capital-Labor Substitution and Economic Efficiency*, *Review of Economics and Statistics*
**43**(3), 225–250. [DOI: 10.2307/1927286](https://doi.org/10.2307/1927286). Section II,
equation (13), derives the production function for capital and labor.
-/

@[expose] public section

open MeasureTheory MathEconLib.Choice MathEconLib.Preferences
open scoped ENNReal

namespace MathEconLib.Demand

variable {Good : Type*} [MeasurableSpace Good] {μ : Measure Good}

/-- The CES aggregator of the quantities `q`, with elasticity of substitution `σ` and weights `b`.
It is the utility of a household that consumes `q`, or the output of a firm that uses the inputs
`q`. Goods are weighted by the measure `μ`.

The formula is meant for `σ > 0` with `σ ≠ 1` and for nonnegative `b` and `q`. Its values are
extended nonnegative numbers, so that zero quantities count correctly when `σ < 1`. A zero quantity
at positive weight then gives an infinite term, and if this happens on a set of positive measure,
the aggregator is zero. A good of weight zero contributes nothing. For `σ < 1` the weights must be
positive on a set of positive measure, because the formula gives infinity when they all vanish. -/
noncomputable def cesAggregator (μ : Measure Good) (σ : ℝ) (b q : Good → ℝ) : ℝ≥0∞ :=
  (∫⁻ i, ENNReal.ofReal (b i) ^ (1 / σ) * ENNReal.ofReal (q i) ^ ((σ - 1) / σ) ∂μ) ^ (σ / (σ - 1))

/-- The CES price index at prices `p`. It is the cost of one unit of the aggregator when spending is
optimal: the cost of a unit of utility for a household, and the unit cost of a firm.
`isLeast_cost_cesAggregator` proves this. The theorems assume that the integral is finite and
positive, so that the index is too. -/
noncomputable def cesPriceIndex (μ : Measure Good) (σ : ℝ) (b p : Good → ℝ) : ℝ :=
  (∫ i, b i * p i ^ (1 - σ) ∂μ) ^ (1 / (1 - σ))

/-- CES demand for good `i` with budget `E` at prices `p`. It is proportional to the real
budget `E / P`. At a given positive real budget `E / P` and positive weight, it falls with the
relative price `p i / P`, with elasticity `σ`. For a continuum of goods it is a quantity per unit of
mass. -/
noncomputable def cesDemand (μ : Measure Good) (σ : ℝ) (b p : Good → ℝ) (E : ℝ) (i : Good) : ℝ :=
  b i * (p i / cesPriceIndex μ σ b p) ^ (-σ) * (E / cesPriceIndex μ σ b p)

/-! ### Tangent bounds for one good -/

/-- Strict tangent-line bound for a concave power at `x₀ > 0`, including `x = 0`. -/
private lemma rpow_lt_tangent {ρ x x₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hx : 0 ≤ x) (hx₀ : 0 < x₀) (hne : x ≠ x₀) :
    x ^ ρ < x₀ ^ ρ + ρ * x₀ ^ (ρ - 1) * (x - x₀) := by
  have hs : -1 ≤ x / x₀ - 1 := by linarith [div_nonneg hx hx₀.le]
  have hs' : x / x₀ - 1 ≠ 0 := by
    rw [sub_ne_zero]; exact fun h => hne ((div_eq_one_iff_eq hx₀.ne').1 h)
  have h := rpow_one_add_lt_one_add_mul_self hs hs' hρ0 hρ1
  rw [add_sub_cancel, Real.div_rpow hx hx₀.le, div_lt_iff₀ (Real.rpow_pos_of_pos hx₀ ρ)] at h
  have hx1 : x₀ ^ ρ = x₀ ^ (ρ - 1) * x₀ := by
    rw [← Real.rpow_add_one hx₀.ne', sub_add_cancel]
  calc x ^ ρ < (1 + ρ * (x / x₀ - 1)) * x₀ ^ ρ := h
    _ = x₀ ^ ρ + ρ * x₀ ^ (ρ - 1) * (x - x₀) := by rw [hx1]; field_simp

/-- Strict tangent-line bound for a power with a negative exponent. -/
private lemma tangent_lt_rpow {ρ x x₀ : ℝ} (hρ : ρ < 0) (hx : 0 < x) (hx₀ : 0 < x₀)
    (hne : x ≠ x₀) : x₀ ^ ρ + ρ * x₀ ^ (ρ - 1) * (x - x₀) < x ^ ρ := by
  have hz : 0 < x / x₀ := div_pos hx hx₀
  have h1 : 1 + ρ * (x / x₀ - 1) < (x / x₀) ^ ρ := by
    have hlog := Real.log_lt_sub_one_of_pos hz fun h => hne ((div_eq_one_iff_eq hx₀.ne').1 h)
    have hexp := Real.add_one_le_exp (Real.log (x / x₀) * ρ)
    rw [Real.rpow_def_of_pos hz]
    nlinarith
  rw [Real.div_rpow hx.le hx₀.le, lt_div_iff₀ (Real.rpow_pos_of_pos hx₀ ρ)] at h1
  have hx1 : x₀ ^ ρ = x₀ ^ (ρ - 1) * x₀ := by
    rw [← Real.rpow_add_one hx₀.ne', sub_add_cancel]
  calc x₀ ^ ρ + ρ * x₀ ^ (ρ - 1) * (x - x₀) = (1 + ρ * (x / x₀ - 1)) * x₀ ^ ρ := by
        rw [hx1]; field_simp
    _ < x ^ ρ := h1

/-- One good's term when `X` is spent on a good of weight `w`. -/
private noncomputable def spendingTerm (ρ w X : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal w * ENNReal.ofReal (X / w) ^ ρ

private lemma spendingTerm_opt {ρ t w : ℝ} (ht : 0 < t) (hw : 0 ≤ w) :
    spendingTerm ρ w (w * t) = ENNReal.ofReal (w * t ^ ρ) := by
  rcases hw.eq_or_lt with rfl | hw
  · simp [spendingTerm]
  · rw [spendingTerm, mul_div_cancel_left₀ _ hw.ne', ENNReal.ofReal_rpow_of_pos ht,
      ← ENNReal.ofReal_mul hw.le]

/-- Substitutes: the term lies below its tangent, strictly away from `w * t`. -/
private lemma spendingTerm_lt {ρ t w X : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ht : 0 < t) (hw : 0 ≤ w)
    (hX : 0 ≤ X) (hne : X ≠ w * t) :
    spendingTerm ρ w X + ENNReal.ofReal (ρ * t ^ (ρ - 1) * (w * t)) <
      ENNReal.ofReal (w * t ^ ρ + ρ * t ^ (ρ - 1) * X) := by
  have hk : 0 < ρ * t ^ (ρ - 1) := mul_pos hρ0 (Real.rpow_pos_of_pos ht _)
  rw [spendingTerm, ENNReal.ofReal_rpow_of_nonneg (div_nonneg hX hw) hρ0.le,
    ← ENNReal.ofReal_mul hw, ← ENNReal.ofReal_add
      (mul_nonneg hw (Real.rpow_nonneg (div_nonneg hX hw) _))
      (mul_nonneg hk.le (mul_nonneg hw ht.le))]
  rcases hw.eq_or_lt with rfl | hw
  · have hX' : 0 < X := lt_of_le_of_ne hX fun h => hne (by simp [← h])
    have := mul_pos hk hX'
    rw [ENNReal.ofReal_lt_ofReal_iff (by simpa using this)]
    simpa using this
  · have h3 : w * (X / w) = X := mul_div_cancel₀ _ hw.ne'
    have h := mul_lt_mul_of_pos_left (rpow_lt_tangent hρ0 hρ1 (div_nonneg hX hw.le) ht
      fun h => hne (by rw [← h, h3])) hw
    have h4 : w * (t ^ ρ + ρ * t ^ (ρ - 1) * (X / w - t)) =
        w * t ^ ρ + ρ * t ^ (ρ - 1) * X - ρ * t ^ (ρ - 1) * (w * t) := by
      linear_combination (ρ * t ^ (ρ - 1)) * h3
    have hpos := mul_pos hw (Real.rpow_pos_of_pos ht ρ)
    rw [ENNReal.ofReal_lt_ofReal_iff (by linarith [mul_nonneg hk.le hX])]
    linarith

/-- Complements: the term lies above its tangent, strictly away from `w * t`. -/
private lemma lt_spendingTerm {ρ t w X : ℝ} (hρ : ρ < 0) (ht : 0 < t) (hw : 0 ≤ w)
    (hX : 0 ≤ X) (hne : X ≠ w * t) :
    ENNReal.ofReal (w * t ^ ρ + -ρ * t ^ (ρ - 1) * (w * t)) <
      spendingTerm ρ w X + ENNReal.ofReal (-ρ * t ^ (ρ - 1) * X) := by
  have hk : 0 < -ρ * t ^ (ρ - 1) := mul_pos (neg_pos.2 hρ) (Real.rpow_pos_of_pos ht _)
  rcases hw.eq_or_lt with rfl | hw
  · have hX' : 0 < X := lt_of_le_of_ne hX fun h => hne (by simp [← h])
    simpa [spendingTerm] using mul_pos hk hX'
  rcases hX.eq_or_lt with rfl | hX
  · have : spendingTerm ρ w 0 = ∞ := by
      rw [spendingTerm, zero_div, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg hρ]
      exact ENNReal.mul_top (by simpa using hw)
    rw [this, top_add]
    exact ENNReal.ofReal_lt_top
  · have hz := div_pos hX hw
    have h3 : w * (X / w) = X := mul_div_cancel₀ _ hw.ne'
    have h := mul_lt_mul_of_pos_left (tangent_lt_rpow hρ hz ht fun h => hne (by rw [← h, h3])) hw
    have h4 : w * (t ^ ρ + ρ * t ^ (ρ - 1) * (X / w - t)) =
        w * t ^ ρ + -ρ * t ^ (ρ - 1) * (w * t) - -ρ * t ^ (ρ - 1) * X := by
      linear_combination (ρ * t ^ (ρ - 1)) * h3
    have hterm := mul_pos hw (Real.rpow_pos_of_pos hz ρ)
    rw [spendingTerm, ENNReal.ofReal_rpow_of_pos hz, ← ENNReal.ofReal_mul hw.le,
      ← ENNReal.ofReal_add hterm.le (mul_pos hk hX).le,
      ENNReal.ofReal_lt_ofReal_iff (add_pos hterm (mul_pos hk hX))]
    linarith

/-! ### Spending and weights -/

section

variable {ρ E : ℝ} {w X : Good → ℝ}

private lemma aemeasurable_spendingTerm (hw : Integrable w μ) (hX : Integrable X μ) :
    AEMeasurable (fun i => spendingTerm ρ (w i) (X i)) μ :=
  hw.aemeasurable.ennreal_ofReal.mul
    ((hX.aemeasurable.div hw.aemeasurable).ennreal_ofReal.pow_const ρ)

private lemma lintegral_line {k s : ℝ} (hk : 0 ≤ k) (hs : 0 ≤ s) (hw : ∀ i, 0 ≤ w i)
    (hw_int : Integrable w μ) (hX : ∀ i, 0 ≤ X i) (hX_int : Integrable X μ) :
    ∫⁻ i, ENNReal.ofReal (w i * s + k * X i) ∂μ =
      ENNReal.ofReal ((∫ i, w i ∂μ) * s) + ENNReal.ofReal (k * ∫ i, X i ∂μ) := by
  have h : Integrable (fun i => w i * s + k * X i) μ :=
    (hw_int.mul_const s).add (hX_int.const_mul k)
  rw [← ofReal_integral_eq_lintegral_ofReal h (Filter.Eventually.of_forall fun i =>
        add_nonneg (mul_nonneg (hw i) hs) (mul_nonneg hk (hX i))),
    integral_add (hw_int.mul_const s) (hX_int.const_mul k), integral_mul_const,
    integral_const_mul, ENNReal.ofReal_add (mul_nonneg (integral_nonneg hw) hs)
      (mul_nonneg hk (integral_nonneg hX))]

/-- The value of spending in proportion to the weights is the best on the budget set, and any plan
that reaches it is that plan at almost every good. -/
private lemma spending_bound (hρ0 : ρ ≠ 0) (hρ1 : ρ < 1) (hE : 0 < E) (hw : ∀ i, 0 ≤ w i)
    (hw_int : Integrable w μ) (hw_pos : 0 < ∫ i, w i ∂μ) (hX : ∀ i, 0 ≤ X i)
    (hX_int : Integrable X μ) (hcost : ∫ i, X i ∂μ ≤ E) :
    (∫⁻ i, spendingTerm ρ (w i) (X i) ∂μ) ^ (1 / ρ) ≤
        ENNReal.ofReal ((∫ i, w i ∂μ) * (E / ∫ i, w i ∂μ) ^ ρ) ^ (1 / ρ) ∧
      (ENNReal.ofReal ((∫ i, w i ∂μ) * (E / ∫ i, w i ∂μ) ^ ρ) ^ (1 / ρ) ≤
          (∫⁻ i, spendingTerm ρ (w i) (X i) ∂μ) ^ (1 / ρ) →
        X =ᵐ[μ] fun i => w i * (E / ∫ i, w i ∂μ)) := by
  set t := E / ∫ i, w i ∂μ with htdef
  have ht : 0 < t := div_pos hE hw_pos
  have hs : 0 ≤ t ^ ρ := (Real.rpow_pos_of_pos ht _).le
  have hopt : ∀ i, 0 ≤ w i * t := fun i => mul_nonneg (hw i) ht.le
  have hopt_int : Integrable (fun i => w i * t) μ := hw_int.mul_const t
  have hsum : ∫ i, w i * t ∂μ = E := by
    rw [integral_mul_const, htdef, mul_div_cancel₀ _ hw_pos.ne']
  have hS := aemeasurable_spendingTerm (ρ := ρ) hw_int hX_int
  rcases lt_or_gt_of_ne hρ0 with hneg | hpos
  · have hk : 0 ≤ -ρ * t ^ (ρ - 1) :=
      mul_nonneg (neg_nonneg.2 hneg.le) (Real.rpow_pos_of_pos ht _).le
    have hkX : AEMeasurable (fun i => ENNReal.ofReal (-ρ * t ^ (ρ - 1) * X i)) μ :=
      (hX_int.aemeasurable.const_mul _).ennreal_ofReal
    have hle : ∀ i, ENNReal.ofReal (w i * t ^ ρ + -ρ * t ^ (ρ - 1) * (w i * t)) ≤
        spendingTerm ρ (w i) (X i) + ENNReal.ofReal (-ρ * t ^ (ρ - 1) * X i) := fun i => by
      by_cases h : X i = w i * t
      · rw [h, spendingTerm_opt ht (hw i),
          ENNReal.ofReal_add (mul_nonneg (hw i) hs) (mul_nonneg hk (hopt i))]
      · exact (lt_spendingTerm hneg ht (hw i) (hX i) h).le
    have hright : ∫⁻ i, (spendingTerm ρ (w i) (X i) +
        ENNReal.ofReal (-ρ * t ^ (ρ - 1) * X i)) ∂μ ≤
        ∫⁻ i, spendingTerm ρ (w i) (X i) ∂μ + ENNReal.ofReal (-ρ * t ^ (ρ - 1) * E) := by
      rw [lintegral_add_right' _ hkX, ← ofReal_integral_eq_lintegral_ofReal (hX_int.const_mul _)
        (Filter.Eventually.of_forall fun i => mul_nonneg hk (hX i)), integral_const_mul]
      gcongr
    have hleft := lintegral_line hk hs hw hw_int hopt hopt_int
    rw [hsum] at hleft
    have hinv : 1 / ρ = -(1 / -ρ) := by rw [div_neg, neg_neg]
    have hinv_pos : 0 < 1 / -ρ := one_div_pos.2 (neg_pos.2 hneg)
    have hanti : ∀ u v : ℝ≥0∞, u ^ (1 / ρ) ≤ v ^ (1 / ρ) ↔ v ≤ u := fun u v => by
      rw [hinv, ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv,
        ENNReal.rpow_le_rpow_iff hinv_pos]
    rw [hanti, hanti]
    refine ⟨?_, fun h => ?_⟩
    · have := (lintegral_mono hle).trans hright
      rw [hleft] at this
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 this
    · have hae := ae_eq_of_ae_le_of_lintegral_le (Filter.Eventually.of_forall hle)
        (by rw [hleft]; exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
        (hS.add hkX) (hright.trans (by rw [hleft]; gcongr))
      filter_upwards [hae] with i hi
      by_contra hne
      exact (lt_spendingTerm hneg ht (hw i) (hX i) hne).ne hi
  · have hk : 0 ≤ ρ * t ^ (ρ - 1) := mul_nonneg hpos.le (Real.rpow_pos_of_pos ht _).le
    have hkw : AEMeasurable (fun i => ENNReal.ofReal (ρ * t ^ (ρ - 1) * (w i * t))) μ :=
      (hopt_int.aemeasurable.const_mul _).ennreal_ofReal
    have hle : ∀ i, spendingTerm ρ (w i) (X i) + ENNReal.ofReal (ρ * t ^ (ρ - 1) * (w i * t)) ≤
        ENNReal.ofReal (w i * t ^ ρ + ρ * t ^ (ρ - 1) * X i) := fun i => by
      by_cases h : X i = w i * t
      · rw [h, spendingTerm_opt ht (hw i),
          ENNReal.ofReal_add (mul_nonneg (hw i) hs) (mul_nonneg hk (hopt i))]
      · exact (spendingTerm_lt hpos hρ1 ht (hw i) (hX i) h).le
    have hleft : ∫⁻ i, (spendingTerm ρ (w i) (X i) +
        ENNReal.ofReal (ρ * t ^ (ρ - 1) * (w i * t))) ∂μ =
        ∫⁻ i, spendingTerm ρ (w i) (X i) ∂μ + ENNReal.ofReal (ρ * t ^ (ρ - 1) * E) := by
      rw [lintegral_add_right' _ hkw, ← ofReal_integral_eq_lintegral_ofReal
        (hopt_int.const_mul _) (Filter.Eventually.of_forall fun i => mul_nonneg hk (hopt i)),
        integral_const_mul, hsum]
    have hright : ∫⁻ i, ENNReal.ofReal (w i * t ^ ρ + ρ * t ^ (ρ - 1) * X i) ∂μ ≤
        ENNReal.ofReal ((∫ i, w i ∂μ) * t ^ ρ) + ENNReal.ofReal (ρ * t ^ (ρ - 1) * E) := by
      rw [lintegral_line hk hs hw hw_int hX hX_int]
      gcongr
    have hinv_pos : 0 < 1 / ρ := one_div_pos.2 hpos
    rw [ENNReal.rpow_le_rpow_iff hinv_pos, ENNReal.rpow_le_rpow_iff hinv_pos]
    have hbest : ∫⁻ i, spendingTerm ρ (w i) (X i) ∂μ ≤
        ENNReal.ofReal ((∫ i, w i ∂μ) * t ^ ρ) := by
      have := (lintegral_mono hle).trans hright
      rw [hleft] at this
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 this
    refine ⟨hbest, fun h => ?_⟩
    have hae := ae_eq_of_ae_le_of_lintegral_le (Filter.Eventually.of_forall hle)
      (by
        rw [hleft]
        exact ENNReal.add_ne_top.2
          ⟨(hbest.trans_lt ENNReal.ofReal_lt_top).ne, ENNReal.ofReal_ne_top⟩)
      ((((hw_int.mul_const _).add (hX_int.const_mul _)).aemeasurable).ennreal_ofReal)
      (hright.trans (by rw [hleft]; gcongr))
    filter_upwards [hae] with i hi
    by_contra hne
    exact (spendingTerm_lt hpos hρ1 ht (hw i) (hX i) hne).ne hi

/-- **CES demand in spending and weights.** Let `ρ < 1` with `ρ ≠ 0`, let the budget `E` be
nonnegative, and let the weights be nonnegative with a finite positive total. A nonnegative plan
maximizes `(∫ w * (X / w) ^ ρ) ^ (1 / ρ)` among plans with total spending at most `E` exactly when
spending is `E * w i / ∫ w` at almost every good. This formula gives no spending to a good of weight
zero. -/
theorem mem_maximizers_spending_iff (hρ0 : ρ ≠ 0) (hρ1 : ρ < 1) (hE : 0 ≤ E) (hw : ∀ i, 0 ≤ w i)
    (hw_int : Integrable w μ) (hw_pos : 0 < ∫ i, w i ∂μ) (hX : ∀ i, 0 ≤ X i) :
    X ∈ maximizers (Preference.ofUtility fun Y : Good → ℝ =>
          (∫⁻ i, ENNReal.ofReal (w i) * ENNReal.ofReal (Y i / w i) ^ ρ ∂μ) ^ (1 / ρ))
        {Y | (∀ i, 0 ≤ Y i) ∧ Integrable Y μ ∧ ∫ i, Y i ∂μ ≤ E} ↔
      X =ᵐ[μ] fun i => E * w i / ∫ k, w k ∂μ := by
  change X ∈ maximizers (Preference.ofUtility fun Y : Good → ℝ =>
    (∫⁻ i, spendingTerm ρ (w i) (Y i) ∂μ) ^ (1 / ρ)) _ ↔ _
  have hform : (fun i => E * w i / ∫ k, w k ∂μ) = fun i => w i * (E / ∫ k, w k ∂μ) := by
    funext i; ring
  have hsum : ∫ i, w i * (E / ∫ k, w k ∂μ) ∂μ = E := by
    rw [integral_mul_const, mul_div_cancel₀ _ hw_pos.ne']
  have hopt_int : Integrable (fun i => w i * (E / ∫ k, w k ∂μ)) μ := hw_int.mul_const _
  have hopt : ∀ i, 0 ≤ w i * (E / ∫ k, w k ∂μ) := fun i =>
    mul_nonneg (hw i) (div_nonneg hE hw_pos.le)
  rw [hform, mem_maximizers_ofUtility, isMaxOn_iff]
  have hvalue : ∀ Y Z : Good → ℝ, Y =ᵐ[μ] Z →
      ∫⁻ i, spendingTerm ρ (w i) (Y i) ∂μ = ∫⁻ i, spendingTerm ρ (w i) (Z i) ∂μ := fun Y Z h =>
    lintegral_congr_ae (by filter_upwards [h] with i hi; rw [hi])
  rcases hE.eq_or_lt with rfl | hE
  · have zero : ∀ Y : Good → ℝ, (∀ i, 0 ≤ Y i) → Integrable Y μ → ∫ i, Y i ∂μ ≤ 0 → Y =ᵐ[μ] 0 :=
      fun Y hY hY_int hb => (integral_eq_zero_iff_of_nonneg hY hY_int).1
        (le_antisymm hb (integral_nonneg hY))
    simp only [zero_div, mul_zero]
    refine ⟨fun h => zero X hX h.1.2.1 h.1.2.2, fun h => ?_⟩
    have hX_int : Integrable X μ := (integrable_zero _ _ _).congr h.symm
    exact ⟨⟨hX, hX_int, by rw [integral_congr_ae h]; simp⟩, fun Y hY => le_of_eq (by
      rw [hvalue Y X ((zero Y hY.1 hY.2.1 hY.2.2).trans h.symm)])⟩
  have hopt_value : ∫⁻ i, spendingTerm ρ (w i) (w i * (E / ∫ k, w k ∂μ)) ∂μ =
      ENNReal.ofReal ((∫ i, w i ∂μ) * (E / ∫ i, w i ∂μ) ^ ρ) := by
    have ht := div_pos hE hw_pos
    simp only [spendingTerm_opt ht (hw _)]
    rw [← ofReal_integral_eq_lintegral_ofReal (hw_int.mul_const _)
      (Filter.Eventually.of_forall fun i => mul_nonneg (hw i) (Real.rpow_pos_of_pos ht _).le),
      integral_mul_const]
  constructor
  · rintro ⟨⟨-, hX_int, hcost⟩, hmax⟩
    refine (spending_bound hρ0 hρ1 hE hw hw_int hw_pos hX hX_int hcost).2 ?_
    rw [← hopt_value]
    exact hmax _ ⟨hopt, hopt_int, hsum.le⟩
  · intro h
    have hX_int : Integrable X μ := hopt_int.congr h.symm
    refine ⟨⟨hX, hX_int, by rw [integral_congr_ae h]; exact hsum.le⟩, fun Y hY => ?_⟩
    rw [hvalue X _ h, hopt_value]
    exact (spending_bound hρ0 hρ1 hE hw hw_int hw_pos hY.1 hY.2.1 hY.2.2).1

end

/-! ### Quantities and prices -/

variable {σ E : ℝ} {b p q : Good → ℝ}

/-- The price index is positive when its integral is. -/
theorem cesPriceIndex_pos (hP_pos : 0 < ∫ i, b i * p i ^ (1 - σ) ∂μ) :
    0 < cesPriceIndex μ σ b p :=
  Real.rpow_pos_of_pos hP_pos _

/-- CES demand without the price index, in terms of prices alone. -/
theorem cesDemand_eq (hσ1 : σ ≠ 1) (hp : ∀ i, 0 < p i)
    (hP_pos : 0 < ∫ i, b i * p i ^ (1 - σ) ∂μ) (i : Good) :
    cesDemand μ σ b p E i = E * b i * p i ^ (-σ) / ∫ k, b k * p k ^ (1 - σ) ∂μ := by
  have hP := cesPriceIndex_pos hP_pos
  have hpow : cesPriceIndex μ σ b p ^ (-σ) * cesPriceIndex μ σ b p =
      ∫ k, b k * p k ^ (1 - σ) ∂μ := by
    rw [← Real.rpow_add_one hP.ne', cesPriceIndex, ← Real.rpow_mul hP_pos.le,
      show 1 / (1 - σ) * (-σ + 1) = 1 by
        have : 1 - σ ≠ 0 := sub_ne_zero.2 (Ne.symm hσ1)
        rw [neg_add_eq_sub]; field_simp, Real.rpow_one]
  have h := (Real.rpow_pos_of_pos hP (-σ)).ne'
  rw [cesDemand, Real.div_rpow (hp i).le hP.le, ← hpow]
  have := hP.ne'
  field_simp

/-- CES demand is nonnegative when the budget and the weights are nonnegative and prices are
positive. -/
theorem cesDemand_nonneg (hE : 0 ≤ E) (hb : ∀ i, 0 ≤ b i) (hp : ∀ i, 0 < p i)
    (hP_pos : 0 < ∫ i, b i * p i ^ (1 - σ) ∂μ) (i : Good) : 0 ≤ cesDemand μ σ b p E i :=
  have hP := cesPriceIndex_pos hP_pos
  mul_nonneg (mul_nonneg (hb i) (Real.rpow_pos_of_pos (div_pos (hp i) hP) _).le)
    (div_nonneg hE hP.le)

/-- Spending on good `i` is the budget times `b i * (p i / P) ^ (1 - σ)`. Under the assumptions of
CES demand and for a positive budget, this factor is the share of the good under counting measure.
In general it is a density: its integral over a measurable set of goods is the share of that set. -/
theorem mul_cesDemand (hp : ∀ i, 0 < p i) (hP_pos : 0 < ∫ i, b i * p i ^ (1 - σ) ∂μ) (i : Good) :
    p i * cesDemand μ σ b p E i = b i * (p i / cesPriceIndex μ σ b p) ^ (1 - σ) * E := by
  have hP := cesPriceIndex_pos hP_pos
  rw [cesDemand, sub_eq_add_neg, Real.rpow_add (div_pos (hp i) hP), Real.rpow_one]
  ring

/-- CES demand spends the whole budget. -/
theorem integral_mul_cesDemand (hσ1 : σ ≠ 1) (hp : ∀ i, 0 < p i)
    (hP_pos : 0 < ∫ i, b i * p i ^ (1 - σ) ∂μ) : ∫ i, p i * cesDemand μ σ b p E i ∂μ = E := by
  have h : ∀ i, p i * cesDemand μ σ b p E i =
      E / (∫ k, b k * p k ^ (1 - σ) ∂μ) * (b i * p i ^ (1 - σ)) := fun i => by
    rw [cesDemand_eq hσ1 hp hP_pos, sub_eq_add_neg 1 σ, Real.rpow_add (hp i), Real.rpow_one]
    ring
  simp only [h]
  rw [integral_const_mul, div_mul_cancel₀ _ hP_pos.ne']

/-- One good's term in the aggregator, in quantities and in spending. -/
private lemma quantity_term_eq {σ b p q : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≠ 1) (hb : 0 ≤ b) (hp : 0 < p)
    (hq : 0 ≤ q) :
    ENNReal.ofReal b ^ (1 / σ) * ENNReal.ofReal q ^ ((σ - 1) / σ) =
      spendingTerm ((σ - 1) / σ) (b * p ^ (1 - σ)) (p * q) := by
  have hinv : 0 < 1 / σ := one_div_pos.2 hσ0
  rcases hb.eq_or_lt with rfl | hb
  · simp [spendingTerm, ENNReal.zero_rpow_of_pos (inv_pos.2 hσ0)]
  have hP := Real.rpow_pos_of_pos hp (1 - σ)
  have hw := mul_pos hb hP
  rcases hq.eq_or_lt with rfl | hq
  · rw [spendingTerm, mul_zero, zero_div, ENNReal.ofReal_zero]
    rcases lt_or_gt_of_ne hσ1 with h | h
    · have h1 : ENNReal.ofReal b ^ (1 / σ) ≠ 0 := by
        rw [ENNReal.ofReal_rpow_of_pos hb]
        simpa using Real.rpow_pos_of_pos hb _
      have h2 : ENNReal.ofReal (b * p ^ (1 - σ)) ≠ 0 := (ENNReal.ofReal_pos.2 hw).ne'
      rw [ENNReal.zero_rpow_of_neg (div_neg_of_neg_of_pos (by linarith) hσ0),
        ENNReal.mul_top h1, ENNReal.mul_top h2]
    · rw [ENNReal.zero_rpow_of_pos (div_pos (by linarith) hσ0), mul_zero, mul_zero]
  have hz := div_pos (mul_pos hp hq) hw
  rw [spendingTerm, ENNReal.ofReal_rpow_of_pos hb, ENNReal.ofReal_rpow_of_pos hq,
    ENNReal.ofReal_rpow_of_pos hz, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hb _).le,
    ← ENNReal.ofReal_mul hw.le]
  congr 1
  have hform : b * p ^ (1 - σ) * (p * q / (b * p ^ (1 - σ))) ^ ((σ - 1) / σ) =
      (b * p ^ (1 - σ)) ^ (1 / σ) * (p * q) ^ ((σ - 1) / σ) := by
    rw [show 1 / σ = 1 - (σ - 1) / σ by field_simp; ring, Real.rpow_sub hw, Real.rpow_one,
      Real.div_rpow (mul_pos hp hq).le hw.le]
    have := (Real.rpow_pos_of_pos hw ((σ - 1) / σ)).ne'
    field_simp
  have hcancel : p ^ ((1 - σ) * (1 / σ)) * p ^ ((σ - 1) / σ) = 1 := by
    rw [← Real.rpow_add hp, show (1 - σ) * (1 / σ) + (σ - 1) / σ = 0 by field_simp; ring,
      Real.rpow_zero]
  rw [hform, Real.mul_rpow hb.le hP.le, Real.mul_rpow hp.le hq.le, ← Real.rpow_mul hp.le]
  linear_combination (-(b ^ (1 / σ) * q ^ ((σ - 1) / σ))) * hcancel

/-- **CES demand.** Let the elasticity of substitution be positive and different from one, the
weights `b` nonnegative, the budget `E` nonnegative, and prices `p` positive. Assume that
`∫ b * p ^ (1 - σ)` is finite and positive, so that the price index is finite and positive too. A
nonnegative plan maximizes the CES aggregator among all nonnegative plans that cost at most `E`
exactly when it equals CES demand at almost every good.

For a household this is demand at the budget `E`. For a firm it is the most productive use of the
input spending `E`. -/
theorem mem_maximizers_cesAggregator_iff_ae_eq_cesDemand (hσ0 : 0 < σ) (hσ1 : σ ≠ 1) (hE : 0 ≤ E)
    (hb : ∀ i, 0 ≤ b i) (hp : ∀ i, 0 < p i)
    (hP_int : Integrable (fun i => b i * p i ^ (1 - σ)) μ)
    (hP_pos : 0 < ∫ i, b i * p i ^ (1 - σ) ∂μ) (hq : ∀ i, 0 ≤ q i) :
    q ∈ maximizers (Preference.ofUtility (cesAggregator μ σ b))
        {q' | (∀ i, 0 ≤ q' i) ∧ Integrable (fun i => p i * q' i) μ ∧ ∫ i, p i * q' i ∂μ ≤ E} ↔
      q =ᵐ[μ] cesDemand μ σ b p E := by
  have hσ' : σ - 1 ≠ 0 := sub_ne_zero.2 hσ1
  have hρ0 : (σ - 1) / σ ≠ 0 := div_ne_zero hσ' hσ0.ne'
  have hρ1 : (σ - 1) / σ < 1 := (div_lt_one hσ0).2 (by linarith)
  have hw : ∀ i, 0 ≤ b i * p i ^ (1 - σ) := fun i =>
    mul_nonneg (hb i) (Real.rpow_pos_of_pos (hp i) _).le
  have hvalue : ∀ q' : Good → ℝ, (∀ i, 0 ≤ q' i) → cesAggregator μ σ b q' =
      (∫⁻ i, ENNReal.ofReal (b i * p i ^ (1 - σ)) *
        ENNReal.ofReal (p i * q' i / (b i * p i ^ (1 - σ))) ^ ((σ - 1) / σ) ∂μ) ^
          (1 / ((σ - 1) / σ)) := fun q' h => by
    rw [cesAggregator, one_div_div]
    congr 1
    exact lintegral_congr fun i => quantity_term_eq hσ0 hσ1 (hb i) (hp i) (h i)
  have hcancel : ∀ (Y : Good → ℝ) i, p i * (Y i / p i) = Y i := fun Y i =>
    mul_div_cancel₀ _ (hp i).ne'
  have hdemand : q =ᵐ[μ] cesDemand μ σ b p E ↔ (fun i => p i * q i) =ᵐ[μ]
      fun i => E * (b i * p i ^ (1 - σ)) / ∫ k, b k * p k ^ (1 - σ) ∂μ := by
    have hpow : ∀ i, p i ^ (1 - σ) = p i * p i ^ (-σ) := fun i => by
      rw [sub_eq_add_neg, Real.rpow_add (hp i), Real.rpow_one]
    constructor <;> intro h <;> filter_upwards [h] with i hi
    · rw [hi, cesDemand_eq hσ1 hp hP_pos, hpow]; ring
    · refine mul_left_cancel₀ (hp i).ne' (hi.trans ?_)
      rw [cesDemand_eq hσ1 hp hP_pos, hpow]; ring
  rw [hdemand, ← mem_maximizers_spending_iff hρ0 hρ1 hE hw hP_int hP_pos
    (fun i => mul_nonneg (hp i).le (hq i))]
  simp only [mem_maximizers_ofUtility, isMaxOn_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨-, hq_int, hcost⟩, hmax⟩
    refine ⟨⟨fun i => mul_nonneg (hp i).le (hq i), hq_int, hcost⟩, fun Y hY => ?_⟩
    have hY0 : ∀ i, 0 ≤ Y i / p i := fun i => div_nonneg (hY.1 i) (hp i).le
    have := hmax (fun i => Y i / p i)
      ⟨hY0, by simpa only [hcancel] using hY.2.1, by simpa only [hcancel] using hY.2.2⟩
    rw [hvalue _ hY0, hvalue q hq] at this
    simpa only [hcancel] using this
  · rintro ⟨⟨-, hq_int, hcost⟩, hmax⟩
    refine ⟨⟨hq, hq_int, hcost⟩, fun q' hq' => ?_⟩
    rw [hvalue q' hq'.1, hvalue q hq]
    exact hmax _ ⟨fun i => mul_nonneg (hp i).le (hq'.1 i), hq'.2.1, hq'.2.2⟩

end MathEconLib.Demand
