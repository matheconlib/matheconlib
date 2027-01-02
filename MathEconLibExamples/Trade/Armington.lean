/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module
public import MathEconLibExamples.Trade.Endowment
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Global optimality of CES expenditure shares

For nonnegative expenditure and positive delivered-price weights, Jensen's
inequality proves that proportional spending maximizes the CES power sum
over the entire budget set, including its boundary. For `σ = a + 1 > 1`,
this is a strictly increasing transform of the CES quantity aggregator after
expressing consumption quantities as spending divided by delivered prices.
The specialized theorem applies to the spending formula in `Endowment`;
kernel symmetry is needed for its destination-denominator convention.

See Paul S. Armington (1969), *A Theory of Demand for Products Distinguished
by Place of Production*, *IMF Staff Papers* **16**(1), 159–178,
[DOI: 10.2307/3866403](https://doi.org/10.2307/3866403).
-/
@[expose] public section
noncomputable section
namespace MathEconLib.Examples.Trade
open scoped BigOperators
variable {I : Type*} [Fintype I] [Nonempty I]

/-- CES expenditure shares exhaust the budget. -/
theorem ces_spending_budget {w : I → ℝ} {E : ℝ} (hw : ∀ i, 0 < w i) :
    (∑ i, E * w i / (∑ k, w k)) = E := by
  have hs : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  rw [← Finset.sum_div, ← Finset.mul_sum]
  exact mul_div_cancel_right₀ E hs.ne'

/-- Concavity of powers proves the global CES spending optimum, including corners. -/
theorem ces_spending_optimal_exponent {r E : ℝ} {w x : I → ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (he : 0 ≤ E) (hw : ∀ i, 0 < w i)
    (hx : ∀ i, 0 ≤ x i) (hb : (∑ i, x i) ≤ E) :
    (∑ i, (w i) ^ (1-r) * (x i) ^ r) ≤
      ∑ i, (w i) ^ (1-r) * (E * w i / (∑ k, w k)) ^ r := by
  classical
  let S := ∑ i, w i
  have hs : 0 < S := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  have hsum : (∑ i, w i / S) = 1 := by rw [← Finset.sum_div]; exact div_self hs.ne'
  have hj := (Real.concaveOn_rpow hr0 hr1).le_map_sum
    (t := Finset.univ) (w := fun i => w i / S) (p := fun i => x i / w i)
    (fun i _ => (div_pos (hw i) hs).le) hsum (fun i _ => div_nonneg (hx i) (hw i).le)
  simp only [smul_eq_mul] at hj
  have havg : (∑ i, w i / S * (x i / w i)) = (∑ i, x i) / S := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [(hw i).ne']
  rw [havg] at hj
  have hp := Real.rpow_le_rpow (div_nonneg (Finset.sum_nonneg (fun i _ => hx i)) hs.le)
    (div_le_div_of_nonneg_right hb hs.le) hr0
  have hbound := mul_le_mul_of_nonneg_left (hj.trans hp) hs.le
  have term (i : I) : (w i) ^ (1-r) * (x i) ^ r =
      S * (w i / S * (x i / w i) ^ r) := by
    rw [Real.rpow_sub (hw i), Real.rpow_one, Real.div_rpow (hx i) (hw i).le]
    field_simp [hs.ne']
  have opt (i : I) : (w i) ^ (1-r) * (E * w i / S) ^ r =
      w i * (E / S) ^ r := by
    rw [show E * w i / S = w i * (E / S) by ring,
      Real.mul_rpow (hw i).le (div_nonneg he hs.le), Real.rpow_sub (hw i), Real.rpow_one]
    have hn := (Real.rpow_pos_of_pos (hw i) r).ne'
    field_simp [hn]
  change (∑ i, (w i) ^ (1-r) * (x i) ^ r) ≤
    ∑ i, (w i) ^ (1-r) * (E * w i / S) ^ r
  simp_rw [opt, term]
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  exact hbound

/-- The usual elasticity parameter is σ = a+1 > 1. Positive delivered-price
weights give spending E*wᵢ/Σw, which globally maximizes the CES power sum. -/
theorem ces_spending_optimal {a E : ℝ} {w x : I → ℝ}
    (ha : 0 < a) (he : 0 ≤ E) (hw : ∀ i, 0 < w i)
    (hx : ∀ i, 0 ≤ x i) (hb : (∑ i, x i) ≤ E) :
    (∑ i, (w i) ^ (1/(a+1)) * (x i) ^ (a/(a+1))) ≤
      ∑ i, (w i) ^ (1/(a+1)) * (E*w i/(∑ k, w k)) ^ (a/(a+1)) := by
  have hd : 0 < a+1 := by linarith
  have hr : a/(a+1) ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hid : 1-a/(a+1) = 1/(a+1) := by field_simp; ring
  simpa only [hid] using ces_spending_optimal_exponent (div_pos ha hd).le hr he hw hx hb


/-- Existing bilateral CES demand is a global optimum of each destination's
spending problem. Symmetry matches the row-indexed denominator convention. -/
theorem CESDemand_spending_optimal {a : ℝ} {q w v : I → ℝ} {K : I → I → ℝ}
    (ha : 0 < a) (hq : ∀ i, 0 < q i) (hw : ∀ i, 0 < w i)
    (hk : ∀ i j, 0 < K i j) (hs : ∀ i j, K i j = K j i)
    (j : I) {x : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hb : (∑ i, x i) ≤ endowmentIncome q v j) :
    (∑ i, (cesWeight a w v i * K i j) ^ (1/(a+1)) * (x i) ^ (a/(a+1))) ≤
    ∑ i, (cesWeight a w v i * K i j) ^ (1/(a+1)) *
      (CESDemand a q w K v i j) ^ (a/(a+1)) := by
  have hp (i : I) : 0 < cesWeight a w v i * K i j :=
    mul_pos (mul_pos (hw i) (Real.exp_pos _)) (hk i j)
  have hd : (∑ i, cesWeight a w v i * K i j) = cesDenominator a w K v j := by
    unfold cesDenominator
    apply Finset.sum_congr rfl
    intro i _
    rw [hs i j, mul_comm]
  have hh := ces_spending_optimal (E := endowmentIncome q v j) ha
    (mul_pos (hq j) (Real.exp_pos _)).le hp hx hb
  have hf (i : I) : endowmentIncome q v j * (cesWeight a w v i * K i j) /
      (∑ k, cesWeight a w v k * K k j) = CESDemand a q w K v i j := by
    rw [hd]
    unfold CESDemand
    ring
  simpa only [hf] using hh

end MathEconLib.Examples.Trade
