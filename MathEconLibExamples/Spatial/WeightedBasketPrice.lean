/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.ForMathlib.BirkhoffHopf
public import MathEconLib.Spatial.Gravity
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Pass-through to weighted finite basket prices

In the finite gravity price-index equation, an origin contributes in proportion to its mass.
The masses multiply the columns of the destination-by-origin trade kernel, so they cancel in
each cross ratio. With positive producer and basket prices and demand elasticity `ϕ > 0`,
the Birkhoff–Hopf estimate bounds the spread of the change in log basket prices by
`(q - 1) / (q + 1)` times the spread of the change in log producer prices.

An example with two origins of masses one and two and three destinations uses shipping costs
one at matching indices and two on the other routes. At elasticity one, doubling the first
producer price moves log basket prices by a spread of at most `Real.log 2 / 3`.
-/

@[expose] public noncomputable section

open MathEconLib.BirkhoffHopf MathEconLib.Spatial.Gravity MeasureTheory
open scoped NNReal Pointwise

namespace MathEconLibExamples.Spatial.WeightedBasketPrice

private theorem spread_mul {S : Type*} (c : ℝ) (f : S → ℝ) :
    spread (fun s ↦ c * f s) = |c| * spread f := by
  change Metric.diam (Set.range (fun s ↦ c • f s)) = |c| * Metric.diam (Set.range f)
  rw [Set.range_smul, diam_smul₀, Real.norm_eq_abs]

private theorem integral_eq_weightedSum {I : Type*} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] (μ : Measure I) [IsFiniteMeasure μ] (f : I → ℝ) :
    (∫ i, f i ∂μ) = ∑ i, μ.real {i} * f i := by
  simpa only [smul_eq_mul] using integral_fintype (μ := μ) (f := f) Integrable.of_finite

section PassThrough

variable {I J : Type*} [Finite I] [Nonempty I] [Finite J] [Nonempty J]
  [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace J]
  {μ : Measure I} [IsFiniteMeasure μ] {K : TradeKernel I J} {ϕ q : ℝ}
  {p p' : I → ℝ} {P P' : J → ℝ}

/-- The spread of the changes in log basket prices is at most `(q - 1) / (q + 1)` times the spread
of the changes in log producer prices when the cross ratios of the positive trade kernel are at
most `q ^ 2`. Both profiles satisfy the price-index equation at the same positive demand
elasticity and with the same positive mass at each origin. -/
theorem weightedBasketPrice_passThrough (hϕ : 0 < ϕ) (hμ : ∀ i, 0 < μ.real {i})
    (hK : ∀ i j, 0 < K i j) (hq : 1 ≤ q)
    (hcross : CrossRatioBound (fun j i ↦ K i j) q)
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) (hP : ∀ j, 0 < P j) (hP' : ∀ j, 0 < P' j)
    (hindex : ∀ j, P j ^ (-ϕ) = ∫ i, K i j * p i ^ (-ϕ) ∂μ)
    (hindex' : ∀ j, P' j ^ (-ϕ) = ∫ i, K i j * p' i ^ (-ϕ) ∂μ) :
    spread (fun j ↦ Real.log (P j) - Real.log (P' j)) ≤
      (q - 1) / (q + 1) * spread (fun i ↦ Real.log (p i) - Real.log (p' i)) := by
  let _ : Fintype I := Fintype.ofFinite I
  let A : Matrix J I ℝ := Matrix.of fun j i ↦ μ.real {i} * K i j
  have hA (j : J) (i : I) : 0 < A j i := mul_pos (hμ i) (hK i j)
  have hAcross : CrossRatioBound A q := by
    intro j l i k
    have h := mul_le_mul_of_nonneg_left (hcross j l i k) (mul_pos (hμ i) (hμ k)).le
    convert h using 1 <;> simp only [A, Matrix.of_apply] <;> ring
  have hlog {r : I → ℝ} {R : J → ℝ} (hr : ∀ i, 0 < r i) (hR : ∀ j, 0 < R j)
      (hRindex : ∀ j, R j ^ (-ϕ) = ∫ i, K i j * r i ^ (-ϕ) ∂μ) (j : J) :
      Real.log (A.mulVec (Real.exp ∘ fun i ↦ -ϕ * Real.log (r i)) j) =
        -ϕ * Real.log (R j) := by
    rw [← Real.log_rpow (hR j), hRindex j, integral_eq_weightedSum]
    simp only [Matrix.mulVec_apply_eq_sum, A, Matrix.of_apply, Function.comp_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.rpow_def_of_pos (hr i), mul_comm (Real.log (r i)) (-ϕ), mul_assoc]
  have hbound := spread_logMulVec_sub_le_linear hA hq hAcross
    (fun i ↦ -ϕ * Real.log (p i)) (fun i ↦ -ϕ * Real.log (p' i))
  apply (mul_le_mul_iff_right₀ hϕ).mp
  simpa only [hlog hp hP hindex, hlog hp' hP' hindex', Pi.sub_def, ← mul_sub, spread_mul,
    abs_neg, abs_of_pos hϕ, mul_left_comm ((q - 1) / (q + 1)) ϕ] using hbound

/-- The log-price bound applies to the price indices of two solutions of the trade equations. -/
theorem weightedBasketPrice_passThrough_of_tradeEquations
    {ν : Measure J} {Y Y' : I → ℝ} {E E' : J → ℝ} {X X' : I → J → ℝ}
    (hϕ : 0 < ϕ) (hμ : ∀ i, 0 < μ.real {i}) (hK : ∀ i j, 0 < K i j)
    (hq : 1 ≤ q) (hcross : CrossRatioBound (fun j i ↦ K i j) q)
    (h : TradeEquations μ ν K ϕ p P Y E X) (h' : TradeEquations μ ν K ϕ p' P' Y' E' X') :
    spread (fun j ↦ Real.log (P j) - Real.log (P' j)) ≤
      (q - 1) / (q + 1) * spread (fun i ↦ Real.log (p i) - Real.log (p' i)) :=
  weightedBasketPrice_passThrough hϕ hμ hK hq hcross
    h.p_pos h'.p_pos h.P_pos h'.P_pos h.price_index h'.price_index

end PassThrough

/-! ## Two origins and three destinations -/

private def originMeasure : Measure (Fin 2) :=
  Measure.dirac 0 + (2 : ℝ≥0) • Measure.dirac 1

private instance : IsFiniteMeasure originMeasure := by
  unfold originMeasure
  infer_instance

private theorem originMeasure_real_singleton (i : Fin 2) :
    originMeasure.real {i} = (![1, 2] : Fin 2 → ℝ) i := by
  rw [originMeasure, measureReal_add_apply]
  fin_cases i <;> norm_num [Set.indicator]

private def rectangularCosts : TradeCosts (Fin 2) (Fin 3) :=
  ⟨fun i j ↦ if i.val = j.val then 1 else 2,
    by intro i j; split_ifs <;> norm_num, measurable_of_finite _⟩

private theorem rectangularKernel_apply (i : Fin 2) (j : Fin 3) :
    rectangularCosts.kernel 1 i j = if i.val = j.val then 1 else 1 / 2 := by
  change (if i.val = j.val then 1 else 2 : ℝ) ^ (-(1 : ℝ)) = _
  rw [Real.rpow_neg_one]
  split_ifs <;> norm_num

/-- In the two-origin, three-destination economy, doubling the price at origin zero changes the
log basket prices by a spread of at most one third of `Real.log 2`. -/
theorem twoOriginThreeDestination_passThrough :
    spread (fun j ↦ Real.log ((![2 / 3, 4 / 9, 4 / 5] : Fin 3 → ℝ) j) -
      Real.log ((![1 / 2, 2 / 5, 2 / 3] : Fin 3 → ℝ) j)) ≤ Real.log 2 / 3 := by
  have hμ (i : Fin 2) : 0 < originMeasure.real {i} := by
    rw [originMeasure_real_singleton]
    fin_cases i <;> norm_num
  have hK (j : Fin 3) (i : Fin 2) :
      1 / 2 ≤ rectangularCosts.kernel 1 i j ∧ rectangularCosts.kernel 1 i j ≤ 1 := by
    rw [rectangularKernel_apply]
    split_ifs <;> norm_num
  have hcross : CrossRatioBound (fun j i ↦ rectangularCosts.kernel 1 i j) 2 := by
    rw [← show (1 : ℝ) / (1 / 2) = 2 by norm_num]
    exact crossRatioBound_div (by norm_num) hK
  have hbound := weightedBasketPrice_passThrough
    (p := ![2, 1]) (p' := ![1, 1]) (P := ![2 / 3, 4 / 9, 4 / 5]) (P' := ![1 / 2, 2 / 5, 2 / 3])
    one_pos hμ (fun i j ↦ (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hK j i).1)
    (by norm_num) hcross
    (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)
    (by intro j; fin_cases j <;> norm_num) (by intro j; fin_cases j <;> norm_num)
    (by
      intro j
      rw [integral_eq_weightedSum]
      fin_cases j <;> norm_num [Fin.sum_univ_two, Real.rpow_neg_one,
        originMeasure_real_singleton, rectangularKernel_apply])
    (by
      intro j
      rw [integral_eq_weightedSum]
      fin_cases j <;> norm_num [Fin.sum_univ_two, Real.rpow_neg_one,
        originMeasure_real_singleton, rectangularKernel_apply])
  have hspread : spread (fun i ↦ Real.log ((![2, 1] : Fin 2 → ℝ) i) -
      Real.log ((![1, 1] : Fin 2 → ℝ) i)) ≤ Real.log 2 := by
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    apply spread_le
    intro i k
    fin_cases i <;> fin_cases k <;> norm_num <;> linarith only [hlog]
  exact hbound.trans <| calc
    _ ≤ (2 - 1) / (2 + 1) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hspread (by norm_num)
    _ = Real.log 2 / 3 := by ring

end MathEconLibExamples.Spatial.WeightedBasketPrice
