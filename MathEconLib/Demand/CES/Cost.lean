/-
Copyright (c) 2026 Feng Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Feng Lin
-/
module

public import MathEconLib.Demand.CES.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.FieldSimp

/-!
# The CES price index and the least cost

The price index `P` is the cost of one unit of the CES aggregate. For a household it is the cost of
a unit of utility, and for a firm it is the unit cost.

## Main results

* `cesPriceIndex_mul_cesAggregator_le`: every nonnegative plan with integrable spending costs at
  least `P` times its aggregate.
* `cost_eq_cesPriceIndex_mul_iff_ae_eq_cesDemand`: equality holds exactly at CES demand, at almost
  every good.
* `cesAggregator_cesDemand` and `cesAggregator_le_div_cesPriceIndex`: the most that a budget `E` can
  buy is `E / P`.
* `isLeast_cost_cesAggregator`: the least cost of reaching at least `Q` is `Q * P`.
* `isMinOn_cost_cesAggregator_iff_ae_eq_cesDemand`: the plans that attain it are CES demand at the
  budget `Q * P`, at almost every good.

All plans under comparison are nonnegative and have integrable spending.

The aggregator has constant returns to scale, so cost minimization does not determine the size of a
firm.
-/

@[expose] public section

open MeasureTheory MathEconLib.Choice MathEconLib.Preferences
open scoped ENNReal

namespace MathEconLib.Demand

variable {Good : Type*} [MeasurableSpace Good] {μ : Measure Good} {σ E Q : ℝ} {b p q : Good → ℝ}

/-- The best value of the budget `E` is `E / P`: the highest utility of a household, or the largest
output from input spending `E`. `cesAggregator_le_div_cesPriceIndex` shows that no affordable plan
does better. -/
theorem cesAggregator_cesDemand (hσ0 : 0 < σ) (hσ1 : σ ≠ 1) (hE : 0 ≤ E) (hb : ∀ i, 0 ≤ b i)
    (hp : ∀ i, 0 < p i) (hP_int : Integrable (fun i => b i * p i ^ (1 - σ)) μ)
    (hP_pos : 0 < ∫ i, b i * p i ^ (1 - σ) ∂μ) :
    cesAggregator μ σ b (cesDemand μ σ b p E) = ENNReal.ofReal (E / cesPriceIndex μ σ b p) := by
  have hσ' : σ - 1 ≠ 0 := sub_ne_zero.2 hσ1
  have hσ'' : 1 - σ ≠ 0 := sub_ne_zero.2 (Ne.symm hσ1)
  set M := ∫ i, b i * p i ^ (1 - σ) ∂μ with hMdef
  have hEM : 0 ≤ E / M := div_nonneg hE hP_pos.le
  have hterm : ∀ i, ENNReal.ofReal (b i) ^ (1 / σ) *
      ENNReal.ofReal (cesDemand μ σ b p E i) ^ ((σ - 1) / σ) =
      ENNReal.ofReal (E / M) ^ ((σ - 1) / σ) * ENNReal.ofReal (b i * p i ^ (1 - σ)) := fun i => by
    rcases (hb i).eq_or_lt with h | h
    · rw [← h]; simp [ENNReal.zero_rpow_of_pos (inv_pos.2 hσ0)]
    have h0 : cesDemand μ σ b p E i = E / M * (b i * p i ^ (-σ)) := by
      rw [cesDemand_eq hσ1 hp hP_pos, ← hMdef]; ring
    have hP := Real.rpow_pos_of_pos (hp i) (-σ)
    have h2 : b i ^ (1 / σ) * b i ^ ((σ - 1) / σ) = b i := by
      rw [← Real.rpow_add h, show 1 / σ + (σ - 1) / σ = 1 by field_simp; ring, Real.rpow_one]
    rw [h0, ENNReal.ofReal_mul hEM, ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top, mul_left_comm, ENNReal.ofReal_rpow_of_pos h,
      ENNReal.ofReal_rpow_of_pos (mul_pos h hP), ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos h _).le,
      Real.mul_rpow h.le hP.le, ← Real.rpow_mul (hp i).le,
      show -σ * ((σ - 1) / σ) = 1 - σ by field_simp; ring, ← mul_assoc, h2]
  have hM := (ENNReal.ofReal_pos.2 hP_pos).ne'
  rw [cesAggregator, lintegral_congr hterm,
    lintegral_const_mul'' _ hP_int.aemeasurable.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hP_int (Filter.Eventually.of_forall fun i =>
      mul_nonneg (hb i) (Real.rpow_pos_of_pos (hp i) _).le), ← hMdef,
    ENNReal.mul_rpow_eq_ite, ite_eq_right (by simp [hM]), ← ENNReal.rpow_mul,
    show (σ - 1) / σ * (σ / (σ - 1)) = 1 by field_simp, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_pos hP_pos, ← ENNReal.ofReal_mul hEM,
    cesPriceIndex, ← hMdef, div_eq_mul_inv E (M ^ (1 / (1 - σ))), ← Real.rpow_neg hP_pos.le,
    show σ / (σ - 1) = 1 + -(1 / (1 - σ)) by
      rw [show 1 - σ = -(σ - 1) by ring]; field_simp; ring,
    Real.rpow_add hP_pos, Real.rpow_one]
  congr 1
  field_simp

/-- No nonnegative plan with integrable spending that costs at most `E` gives more than `E / P`. -/
theorem cesAggregator_le_div_cesPriceIndex (hσ0 : 0 < σ) (hσ1 : σ ≠ 1) (hb : ∀ i, 0 ≤ b i)
    (hp : ∀ i, 0 < p i) (hP_int : Integrable (fun i => b i * p i ^ (1 - σ)) μ)
    (hP_pos : 0 < ∫ i, b i * p i ^ (1 - σ) ∂μ) (hq : ∀ i, 0 ≤ q i)
    (hq_int : Integrable (fun i => p i * q i) μ) (hcost : ∫ i, p i * q i ∂μ ≤ E) :
    cesAggregator μ σ b q ≤ ENNReal.ofReal (E / cesPriceIndex μ σ b p) := by
  have hE : 0 ≤ E := (integral_nonneg fun i => mul_nonneg (hp i).le (hq i)).trans hcost
  have h := (mem_maximizers_cesAggregator_iff_ae_eq_cesDemand hσ0 hσ1 hE hb hp hP_int hP_pos
    (cesDemand_nonneg hE hb hp hP_pos)).2 Filter.EventuallyEq.rfl
  rw [← cesAggregator_cesDemand hσ0 hσ1 hE hb hp hP_int hP_pos]
  exact h.2 ⟨hq, hq_int, hcost⟩

/-- **Spending and the price index.** Every nonnegative plan with integrable spending
costs at least the price index times the value of the aggregator. -/
theorem cesPriceIndex_mul_cesAggregator_le (hσ0 : 0 < σ) (hσ1 : σ ≠ 1) (hb : ∀ i, 0 ≤ b i)
    (hp : ∀ i, 0 < p i) (hP_int : Integrable (fun i => b i * p i ^ (1 - σ)) μ)
    (hP_pos : 0 < ∫ i, b i * p i ^ (1 - σ) ∂μ) (hq : ∀ i, 0 ≤ q i)
    (hq_int : Integrable (fun i => p i * q i) μ) :
    ENNReal.ofReal (cesPriceIndex μ σ b p) * cesAggregator μ σ b q ≤
      ENNReal.ofReal (∫ i, p i * q i ∂μ) := by
  have hP := cesPriceIndex_pos hP_pos
  refine (mul_le_mul_right
    (cesAggregator_le_div_cesPriceIndex hσ0 hσ1 hb hp hP_int hP_pos hq hq_int le_rfl) _).trans ?_
  rw [← ENNReal.ofReal_mul hP.le, mul_div_cancel₀ _ hP.ne']

/-- **Spending is the price index times the aggregator exactly at CES demand.** A nonnegative plan
with integrable spending costs `P` times the value of the aggregator exactly when it equals CES
demand at its own total spending, at almost every good. -/
theorem cost_eq_cesPriceIndex_mul_iff_ae_eq_cesDemand (hσ0 : 0 < σ) (hσ1 : σ ≠ 1)
    (hb : ∀ i, 0 ≤ b i) (hp : ∀ i, 0 < p i)
    (hP_int : Integrable (fun i => b i * p i ^ (1 - σ)) μ)
    (hP_pos : 0 < ∫ i, b i * p i ^ (1 - σ) ∂μ) (hq : ∀ i, 0 ≤ q i)
    (hq_int : Integrable (fun i => p i * q i) μ) :
    ENNReal.ofReal (∫ i, p i * q i ∂μ) =
        ENNReal.ofReal (cesPriceIndex μ σ b p) * cesAggregator μ σ b q ↔
      q =ᵐ[μ] cesDemand μ σ b p (∫ i, p i * q i ∂μ) := by
  have hP := cesPriceIndex_pos hP_pos
  have hC : 0 ≤ ∫ i, p i * q i ∂μ := integral_nonneg fun i => mul_nonneg (hp i).le (hq i)
  have hsplit : ENNReal.ofReal (∫ i, p i * q i ∂μ) = ENNReal.ofReal (cesPriceIndex μ σ b p) *
      ENNReal.ofReal ((∫ i, p i * q i ∂μ) / cesPriceIndex μ σ b p) := by
    rw [← ENNReal.ofReal_mul hP.le, mul_div_cancel₀ _ hP.ne']
  rw [← mem_maximizers_cesAggregator_iff_ae_eq_cesDemand hσ0 hσ1 hC hb hp hP_int hP_pos hq]
  constructor
  · intro h
    rw [hsplit] at h
    have hvalue := (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 hP).ne' ENNReal.ofReal_ne_top).1 h
    refine ⟨⟨hq, hq_int, le_rfl⟩, fun z hz => ?_⟩
    change cesAggregator μ σ b z ≤ cesAggregator μ σ b q
    rw [← hvalue]
    exact cesAggregator_le_div_cesPriceIndex hσ0 hσ1 hb hp hP_int hP_pos hz.1 hz.2.1 hz.2.2
  · intro h
    have hopt := (mem_maximizers_cesAggregator_iff_ae_eq_cesDemand hσ0 hσ1 hC hb hp hP_int hP_pos
      (cesDemand_nonneg hC hb hp hP_pos)).2 Filter.EventuallyEq.rfl
    have h1 : cesAggregator μ σ b (cesDemand μ σ b p _) ≤ cesAggregator μ σ b q := h.2 hopt.1
    rw [cesAggregator_cesDemand hσ0 hσ1 hC hb hp hP_int hP_pos] at h1
    refine le_antisymm ?_
      (cesPriceIndex_mul_cesAggregator_le hσ0 hσ1 hb hp hP_int hP_pos hq hq_int)
    rw [hsplit]
    exact mul_le_mul_right h1 _

/-- Producing at least `Q` costs at least `Q * P`. -/
private lemma mul_cesPriceIndex_le_cost (hσ0 : 0 < σ) (hσ1 : σ ≠ 1) (hb : ∀ i, 0 ≤ b i)
    (hp : ∀ i, 0 < p i) (hP_int : Integrable (fun i => b i * p i ^ (1 - σ)) μ)
    (hP_pos : 0 < ∫ i, b i * p i ^ (1 - σ) ∂μ) (hq : ∀ i, 0 ≤ q i)
    (hq_int : Integrable (fun i => p i * q i) μ) (hout : ENNReal.ofReal Q ≤ cesAggregator μ σ b q) :
    Q * cesPriceIndex μ σ b p ≤ ∫ i, p i * q i ∂μ := by
  have hP := cesPriceIndex_pos hP_pos
  have hC : 0 ≤ ∫ i, p i * q i ∂μ := integral_nonneg fun i => mul_nonneg (hp i).le (hq i)
  have := hout.trans
    (cesAggregator_le_div_cesPriceIndex hσ0 hσ1 hb hp hP_int hP_pos hq hq_int le_rfl)
  rw [ENNReal.ofReal_le_ofReal_iff (div_nonneg hC hP.le)] at this
  exact (le_div_iff₀ hP).1 this

/-- **Cost minimization with a CES production function.** Let `σ` be positive and different from
one, the weights `b` nonnegative, input prices `p` positive, and `∫ b * p ^ (1 - σ)` finite and
positive. A nonnegative input plan with integrable spending produces at least `Q` at the lowest cost
exactly when it equals CES demand at the budget `Q * P`, at almost every input. The comparison
covers all such plans. The target `Q` is nonnegative. For a household this is the cheapest way to
reach the utility `Q`. -/
theorem isMinOn_cost_cesAggregator_iff_ae_eq_cesDemand (hσ0 : 0 < σ) (hσ1 : σ ≠ 1) (hQ : 0 ≤ Q)
    (hb : ∀ i, 0 ≤ b i) (hp : ∀ i, 0 < p i)
    (hP_int : Integrable (fun i => b i * p i ^ (1 - σ)) μ)
    (hP_pos : 0 < ∫ i, b i * p i ^ (1 - σ) ∂μ) (hq : ∀ i, 0 ≤ q i)
    (hq_int : Integrable (fun i => p i * q i) μ) :
    ENNReal.ofReal Q ≤ cesAggregator μ σ b q ∧
        IsMinOn (fun q' => ∫ i, p i * q' i ∂μ) {q' | (∀ i, 0 ≤ q' i) ∧
          Integrable (fun i => p i * q' i) μ ∧ ENNReal.ofReal Q ≤ cesAggregator μ σ b q'} q ↔
      q =ᵐ[μ] cesDemand μ σ b p (Q * cesPriceIndex μ σ b p) := by
  have hP := cesPriceIndex_pos hP_pos
  have hE : 0 ≤ Q * cesPriceIndex μ σ b p := mul_nonneg hQ hP.le
  have hdemand := mem_maximizers_cesAggregator_iff_ae_eq_cesDemand (q := q) hσ0 hσ1 hE hb hp
    hP_int hP_pos hq
  have hopt := (mem_maximizers_cesAggregator_iff_ae_eq_cesDemand hσ0 hσ1 hE hb hp hP_int hP_pos
    (cesDemand_nonneg hE hb hp hP_pos)).2 Filter.EventuallyEq.rfl
  have hvalue := cesAggregator_cesDemand hσ0 hσ1 hE hb hp hP_int hP_pos
  rw [mul_div_cancel_right₀ _ hP.ne'] at hvalue
  rw [← hdemand, isMinOn_iff]
  constructor
  · rintro ⟨hout, hmin⟩
    have hcost := (hmin _ ⟨hopt.1.1, hopt.1.2.1, hvalue.ge⟩).trans hopt.1.2.2
    refine ⟨⟨hq, hq_int, hcost⟩, fun z hz => ?_⟩
    have := cesAggregator_le_div_cesPriceIndex hσ0 hσ1 hb hp hP_int hP_pos hz.1 hz.2.1 hz.2.2
    rw [mul_div_cancel_right₀ _ hP.ne'] at this
    exact this.trans hout
  · intro h
    refine ⟨?_, fun q' hq' => h.1.2.2.trans
      (mul_cesPriceIndex_le_cost hσ0 hσ1 hb hp hP_int hP_pos hq'.1 hq'.2.1 hq'.2.2)⟩
    rw [← hvalue]
    exact h.2 hopt.1

/-- **The least cost is the target times the price index.** Let `σ`, the weights, and the prices be
as in CES demand. Among nonnegative plans with integrable spending, the least cost of reaching at
least `Q ≥ 0` is `Q * P`, so the price index is the cost of one unit. -/
theorem isLeast_cost_cesAggregator (hσ0 : 0 < σ) (hσ1 : σ ≠ 1) (hQ : 0 ≤ Q) (hb : ∀ i, 0 ≤ b i)
    (hp : ∀ i, 0 < p i) (hP_int : Integrable (fun i => b i * p i ^ (1 - σ)) μ)
    (hP_pos : 0 < ∫ i, b i * p i ^ (1 - σ) ∂μ) :
    IsLeast ((fun q' : Good → ℝ => ∫ i, p i * q' i ∂μ) '' {q' | (∀ i, 0 ≤ q' i) ∧
        Integrable (fun i => p i * q' i) μ ∧ ENNReal.ofReal Q ≤ cesAggregator μ σ b q'})
      (Q * cesPriceIndex μ σ b p) := by
  have hP := cesPriceIndex_pos hP_pos
  have hE : 0 ≤ Q * cesPriceIndex μ σ b p := mul_nonneg hQ hP.le
  have hnn := cesDemand_nonneg (σ := σ) hE hb hp hP_pos
  have hopt := (mem_maximizers_cesAggregator_iff_ae_eq_cesDemand hσ0 hσ1 hE hb hp hP_int
    hP_pos hnn).2 Filter.EventuallyEq.rfl
  have hvalue := cesAggregator_cesDemand hσ0 hσ1 hE hb hp hP_int hP_pos
  rw [mul_div_cancel_right₀ _ hP.ne'] at hvalue
  refine ⟨⟨_, ⟨hnn, hopt.1.2.1, hvalue.ge⟩, ?_⟩, ?_⟩
  · exact le_antisymm hopt.1.2.2
      (mul_cesPriceIndex_le_cost hσ0 hσ1 hb hp hP_int hP_pos hnn hopt.1.2.1 hvalue.ge)
  · rintro _ ⟨q', hq', rfl⟩
    exact mul_cesPriceIndex_le_cost hσ0 hσ1 hb hp hP_int hP_pos hq'.1 hq'.2.1 hq'.2.2

end MathEconLib.Demand
