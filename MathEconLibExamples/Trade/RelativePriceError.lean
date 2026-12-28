/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.ForMathlib.BirkhoffHopf
public import MathEconLibExamples.Trade.HatAlgebra
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relative log-price errors in the changes system

The spread of a log-price error measures the largest absolute error in a bilateral log-price
difference. For `a > 0` and positive coefficients with cross ratios bounded by `q ^ 2`, where
`1 ≤ q`, the price update contracts this spread by `a / (a + 1) * ((q - 1) / (q + 1))`.

In the changes system, `A i j * L i j` is the counterfactual coefficient after a multiplicative
change `L i j`. Rescaling by an arbitrary fixed reference log-price vector `v` multiplies each
row and column by positive factors that cancel in the cross ratios. The resulting residual bound
complements the sup-norm bound for the log-price changes in `priceChanges_residual_bound`.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Trade

open BirkhoffHopf
open scoped Pointwise

variable {I : Type*}

private theorem crossRatioBound_priceShares_mul {A L : I → I → ℝ} {q : ℝ}
    (hcross : CrossRatioBound (fun i j ↦ A i j * L i j) q) (a : ℝ) (v : I → ℝ) :
    CrossRatioBound (fun i j ↦ priceShares a A v i j * L i j) q := by
  let r (i : I) := (Real.exp ((a + 1) * v i))⁻¹
  let c (j : I) := Real.exp (-a * v j)
  have hrescale (i j : I) : priceShares a A v i j * L i j = r i * c j * (A i j * L i j) := by
    dsimp [priceShares, r, c]
    rw [div_eq_mul_inv]
    ring
  intro i k j l
  simp only [hrescale]
  have hnonneg : 0 ≤ (r i * r k) * (c j * c l) := by
    dsimp [r, c]
    positivity
  convert mul_le_mul_of_nonneg_left (hcross i k j l) hnonneg using 1 <;> ring

private theorem spread_mul (t : ℝ) (f : I → ℝ) :
    spread (fun i ↦ t * f i) = |t| * spread f := by
  change Metric.diam (Set.range (fun i ↦ t • f i)) = |t| * Metric.diam (Set.range f)
  rw [Set.range_smul, diam_smul₀, Real.norm_eq_abs]

private theorem spread_sub_triangle [Finite I] [Nonempty I] (x y z : I → ℝ) :
    spread (x - z) ≤ spread (x - y) + spread (y - z) := by
  apply spread_le
  intro i j
  have hxy := (le_abs_self _).trans (abs_sub_le_spread (Set.finite_range (x - y)).isBounded i j)
  have hyz := (le_abs_self _).trans (abs_sub_le_spread (Set.finite_range (y - z)).isBounded i j)
  simp only [Pi.sub_apply] at hxy hyz ⊢
  linarith only [hxy, hyz]

variable [Fintype I]

/-- The log-price update contracts the spread of the difference between two log-price profiles.
The parameter `q` bounds the cross ratios of the coefficient matrix by `q ^ 2`. -/
theorem priceMap_spread_contracting [Nonempty I] {a q : ℝ} {B : I → I → ℝ}
    (ha : 0 < a) (hB : ∀ i j, 0 < B i j) (hq : 1 ≤ q) (hcross : CrossRatioBound B q)
    (v w : I → ℝ) :
    spread (priceMap a B v - priceMap a B w) ≤
      (a / (a + 1)) * ((q - 1) / (q + 1)) * spread (v - w) := by
  let u (x : I → ℝ) (i : I) := -a * x i
  let logSum (x : I → ℝ) (i : I) := Real.log (Matrix.mulVec B (Real.exp ∘ u x) i)
  let d (i : I) := logSum v i - logSum w i
  have hd : priceMap a B v - priceMap a B w = fun i ↦ (a + 1)⁻¹ * d i := by
    funext i
    change logSum v i / (a + 1) - logSum w i / (a + 1) = (a + 1)⁻¹ * (logSum v i - logSum w i)
    rw [← sub_div, div_eq_inv_mul]
  have hin : spread (u v - u w) = a * spread (v - w) := by
    simpa only [u, Pi.sub_def, mul_sub, abs_neg, abs_of_pos ha] using
      spread_mul (-a) (v - w)
  have hainv : 0 ≤ (a + 1)⁻¹ := by positivity
  have hlog : spread d ≤ ((q - 1) / (q + 1)) * spread (u v - u w) :=
    spread_logMulVec_sub_le_linear (A := B) hB hq hcross (u v) (u w)
  rw [hin] at hlog
  rw [hd]
  calc
    _ = (a + 1)⁻¹ * spread d := by
      simpa only [abs_of_nonneg hainv] using spread_mul (a + 1)⁻¹ d
    _ ≤ (a + 1)⁻¹ * (((q - 1) / (q + 1)) * (a * spread (v - w))) :=
      mul_le_mul_of_nonneg_left hlog hainv
    _ = _ := by ring

/-- The spread of the update residual divided by one minus the contraction factor bounds the
largest error in a bilateral log-price change. The exact change `hStar` solves the counterfactual
system at `v + hStar`. The cross-ratio bound applies to the coefficients `A i j * L i j`. -/
theorem priceChanges_spread_residual_bound [Nonempty I] {a q : ℝ} {A L : I → I → ℝ}
    (ha : 0 < a) (hA : ∀ i j, 0 < A i j) (hL : ∀ i j, 0 < L i j)
    (hq : 1 ≤ q) (hcross : CrossRatioBound (fun i j ↦ A i j * L i j) q)
    (v : I → ℝ) {hStar : I → ℝ}
    (hh : PriceSystem a (fun i j ↦ A i j * L i j) (fun i ↦ v i + hStar i))
    (h : I → ℝ) :
    spread (h - hStar) ≤ spread (h - priceMap a (fun i j ↦ priceShares a A v i j * L i j) h) /
      (1 - (a / (a + 1)) * ((q - 1) / (q + 1))) := by
  let B (i j : I) := priceShares a A v i j * L i j
  let κ := (a / (a + 1)) * ((q - 1) / (q + 1))
  have hB (i j : I) : 0 < B i j := mul_pos (priceShares_pos hA v i j) (hL i j)
  have hfixed : priceMap a B hStar = hStar :=
    (priceSystem_iff_fixed ha hB hStar).mp ((priceSystem_changes_iff a A L v hStar).mp hh)
  have hκ : κ < 1 := calc
    κ ≤ a / (a + 1) := mul_le_of_le_one_right (by positivity)
      ((div_le_one (by linarith : 0 < q + 1)).2 (by linarith))
    _ < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hcontraction : spread (priceMap a B h - hStar) ≤ κ * spread (h - hStar) := by
    simpa only [hfixed] using
      priceMap_spread_contracting ha hB hq (crossRatioBound_priceShares_mul hcross a v) h hStar
  change spread (h - hStar) ≤ spread (h - priceMap a B h) / (1 - κ)
  apply (le_div_iff₀ (sub_pos.mpr hκ)).2
  linarith only [spread_sub_triangle h (priceMap a B h) hStar, hcontraction]

/-- With `a = 1`, quadrupling one home coefficient from a symmetric two-region baseline with zero
reference log prices gives a residual multiplier of `6 / 5` for the relative log-price error. -/
example (h : Bool → ℝ) :
    let A (_ _ : Bool) : ℝ := 1 / 2
    let L (i j : Bool) : ℝ := if i && j then 4 else 1
    ∃ hStar : Bool → ℝ, PriceSystem 1 (fun i j ↦ A i j * L i j) hStar ∧
      |(h true - h false) - (hStar true - hStar false)| ≤
        6 / 5 * spread (h - priceMap 1 (fun i j ↦ priceShares 1 A 0 i j * L i j) h) := by
  intro A L
  have ha : (0 : ℝ) < 1 := by norm_num
  have hA (i j : Bool) : 0 < A i j := by norm_num [A]
  have hL (i j : Bool) : 0 < L i j := by cases i <;> cases j <;> norm_num [L]
  have hcross : CrossRatioBound (fun i j ↦ A i j * L i j) 2 := by
    intro i k j l
    cases i <;> cases k <;> cases j <;> cases l <;> norm_num [A, L]
  obtain ⟨hStar, hh, _⟩ := existsUnique_priceChanges ha hA hL 0
  refine ⟨hStar, by simpa only [Pi.zero_apply, zero_add] using hh, ?_⟩
  calc
    _ ≤ spread (h - hStar) := by
      have hpair : (h - hStar) true - (h - hStar) false =
          (h true - h false) - (hStar true - hStar false) := by
        simp only [Pi.sub_apply]
        ring
      simpa only [hpair] using abs_sub_le_spread (Set.finite_range (h - hStar)).isBounded true false
    _ ≤ _ := by
      convert priceChanges_spread_residual_bound ha hA hL (by norm_num) hcross 0 hh h using 1
      ring

end MathEconLib.Examples.Trade
