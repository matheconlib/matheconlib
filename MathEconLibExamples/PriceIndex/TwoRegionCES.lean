/-
Copyright (c) 2026 Feng Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Feng Lin
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathEconLib.ForMathlib.BirkhoffHopf
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Pass-through to CES basket prices in two regions

Two regions each produce one good. Consumers have constant elasticity of substitution (CES) demand
with unit weights and elasticity of substitution `σ = 2`. Shipping a good multiplies its price by
one at home and by two across regions. At producer prices `p`, the basket price in region `j` is

`P j = (∑ i, (shippingCost i j * p i) ^ (1 - σ)) ^ (1 / (1 - σ))`.

How much of a change in the relative producer price `p 0 / p 1` passes through to the relative
basket price `P 0 / P 1`? The trade weights `1 / shippingCost i j` form a positive matrix whose
largest cross ratio is four, so the Birkhoff-Hopf theorem applies with `q = 2`.

Compare any two positive producer-price profiles and let `s` be the absolute change in
`log (p 0 / p 1)`. The absolute change in `log (P 0 / P 1)` is at most `modulus 2 s`, which is at
most `s / 3`. It is strictly below `s / 3` whenever the relative producer price changes.

One third is the limiting pass-through for small changes around equal producer prices. The closed
form `logRelativeBasketPrice` confirms this independently of the theorem.

## Main statements

* `crossRatioBound_tradeWeight`, `two_le_of_crossRatioBound`: The smallest admissible `q` is two.
* `basketPrice_passThrough`: The nonlinear, linear, and strict bounds on pass-through.
* `logRelative_basketPrice_eq_of_eq`: Without a change in the relative producer price, the relative
  basket price does not change, even if the producer-price profiles differ.
* `logRelative_basketPrice_eq`: The closed form of the log relative basket price.
* `hasDerivAt_logRelativeBasketPrice_zero`: The slope at equal producer prices is one third.
-/

@[expose] public noncomputable section

open MathEconLib.BirkhoffHopf

namespace MathEconLibExamples.PriceIndex.TwoRegionCES

/-! ## The economy -/

/-- Iceberg cost of shipping from origin `i` to destination `j`: one at home, two across regions. -/
def shippingCost (i j : Fin 2) : ℝ :=
  if i = j then 1 else 2

/-- The CES basket price in region `j` at producer prices `p`, with unit weights and elasticity of
substitution two. See `basketPrice_eq_ces` for the usual CES formula. The formula is a price index
only at positive producer prices. Elsewhere it still returns a number, because `0⁻¹ = 0` in Lean. -/
def basketPrice (p : Fin 2 → ℝ) (j : Fin 2) : ℝ :=
  (∑ i, (shippingCost i j)⁻¹ * (p i)⁻¹)⁻¹

/-- Trade weights with destinations in rows and origins in columns. -/
def tradeWeight : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun j i ↦ (shippingCost i j)⁻¹

/-- The log price in region `0` relative to region `1`, meaningful for positive prices. -/
def logRelative (P : Fin 2 → ℝ) : ℝ :=
  Real.log (P 0 / P 1)

/-- `basketPrice` agrees with the CES formula `(∑ i, (τ i j * p i) ^ (1 - σ)) ^ (1 / (1 - σ))` at
`σ = 2`. The identity holds for all real `p`. Its reading as a price index needs positive prices. -/
theorem basketPrice_eq_ces (p : Fin 2 → ℝ) (j : Fin 2) :
    basketPrice p j =
      (∑ i, (shippingCost i j * p i) ^ (1 - 2 : ℝ)) ^ (1 / (1 - 2) : ℝ) := by
  rw [show (1 / (1 - 2) : ℝ) = -1 by norm_num, show (1 - 2 : ℝ) = -1 by norm_num]
  simp only [basketPrice, Real.rpow_neg_one, mul_inv_rev, mul_comm]

theorem basketPrice_pos {p : Fin 2 → ℝ} (hp : ∀ i, 0 < p i) (j : Fin 2) : 0 < basketPrice p j := by
  apply inv_pos.mpr
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro i _
  have h : 0 < shippingCost i j := by
    unfold shippingCost
    split <;> norm_num
  exact mul_pos (inv_pos.mpr h) (inv_pos.mpr (hp i))

/-! ## Trade weights satisfy the cross-ratio bound with `q = 2` -/

theorem tradeWeight_pos (j i : Fin 2) : 0 < tradeWeight j i := by
  change 0 < (shippingCost i j)⁻¹
  unfold shippingCost
  split <;> norm_num

/-- Every trade weight lies between `1 / 2` and `1`, so every cross ratio is at most
`(1 / (1 / 2)) ^ 2 = 2 ^ 2 = 4`. -/
theorem crossRatioBound_tradeWeight : CrossRatioBound tradeWeight 2 := by
  rw [← show (1 : ℝ) / (1 / 2) = 2 by norm_num]
  apply crossRatioBound_div (by norm_num)
  intro j i
  change 1 / 2 ≤ (shippingCost i j)⁻¹ ∧ (shippingCost i j)⁻¹ ≤ 1
  unfold shippingCost
  split <;> norm_num

/-- The cross ratio of home to foreign weights equals four, so no smaller `q` is admissible. -/
theorem two_le_of_crossRatioBound {q : ℝ} (hq : 1 ≤ q) (h : CrossRatioBound tradeWeight q) :
    2 ≤ q := by
  have hcross : 1 ≤ q ^ 2 * (1 / 4) := by
    have hdiag := h 0 1 0 1
    norm_num [tradeWeight, shippingCost] at hdiag ⊢
    exact hdiag
  by_contra! hq'
  nlinarith [mul_pos (sub_pos.mpr hq') (show 0 < q + 2 by linarith)]

/-! ## Pass-through -/

/-- The matrix operator maps minus log producer prices to minus log basket prices. -/
theorem log_mulVec_tradeWeight {p : Fin 2 → ℝ} (hp : ∀ i, 0 < p i) (j : Fin 2) :
    Real.log (tradeWeight.mulVec (Real.exp ∘ fun i ↦ -Real.log (p i)) j) =
      -Real.log (basketPrice p j) := by
  rw [basketPrice, Real.log_inv, neg_neg]
  simp only [Matrix.mulVec_apply_eq_sum, tradeWeight, Matrix.of_apply, Function.comp_apply,
    Real.exp_neg, Real.exp_log (hp _)]

/-- The spread of two values is their absolute difference. -/
private theorem spread_fin_two (f : Fin 2 → ℝ) : spread f = |f 0 - f 1| := by
  have hrange : Set.range f = {f 0, f 1} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact Set.mem_range_self 0
      · exact Set.mem_range_self 1
  rw [spread, hrange, Metric.diam_pair, Real.dist_eq]

/-- The spread of differences of negative logs is the absolute change in log relative price. -/
private theorem spread_neg_log_sub {p p' : Fin 2 → ℝ} (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) :
    spread (fun i ↦ -Real.log (p i) - -Real.log (p' i)) =
      |logRelative p - logRelative p'| := by
  rw [spread_fin_two]
  calc
    _ = |-(logRelative p - logRelative p')| := by
      congr 1
      simp only [logRelative, Real.log_div (hp 0).ne' (hp 1).ne',
        Real.log_div (hp' 0).ne' (hp' 1).ne']
      ring
    _ = _ := abs_neg _

/-- The matrix output spread is the absolute change in the log relative basket price. -/
private theorem spread_log_mulVec_tradeWeight_sub {p p' : Fin 2 → ℝ} (hp : ∀ i, 0 < p i)
    (hp' : ∀ i, 0 < p' i) :
    spread (fun j ↦ Real.log (tradeWeight.mulVec (Real.exp ∘ fun i ↦ -Real.log (p i)) j) -
      Real.log (tradeWeight.mulVec (Real.exp ∘ fun i ↦ -Real.log (p' i)) j)) =
      |logRelative (basketPrice p) - logRelative (basketPrice p')| := by
  simpa only [log_mulVec_tradeWeight hp, log_mulVec_tradeWeight hp'] using
    spread_neg_log_sub (basketPrice_pos hp) (basketPrice_pos hp')

/-- **Pass-through from producer prices to basket prices.** Compare any two positive producer-price
profiles, and let `s` be the absolute change in the log relative producer price. The absolute change
in the log relative basket price is at most `modulus 2 s`, which is at most `s / 3`. If the relative
producer price changes at all, strictly less than one third of the change passes through. -/
theorem basketPrice_passThrough {p p' : Fin 2 → ℝ} (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) :
    |logRelative (basketPrice p) - logRelative (basketPrice p')| ≤
        modulus 2 |logRelative p - logRelative p'| ∧
      modulus 2 |logRelative p - logRelative p'| ≤ |logRelative p - logRelative p'| / 3 ∧
      (logRelative p ≠ logRelative p' →
        |logRelative (basketPrice p) - logRelative (basketPrice p')| <
          |logRelative p - logRelative p'| / 3) := by
  have hbound : |logRelative (basketPrice p) - logRelative (basketPrice p')| ≤
      modulus 2 |logRelative p - logRelative p'| := by
    simpa only [Pi.sub_def, spread_neg_log_sub hp hp', spread_log_mulVec_tradeWeight_sub hp hp']
      using spread_logMulVec_sub_le tradeWeight_pos (by norm_num) crossRatioBound_tradeWeight
        (fun i ↦ -Real.log (p i)) (fun i ↦ -Real.log (p' i))
  have hstrict (hs : 0 < |logRelative p - logRelative p'|) :
      modulus 2 |logRelative p - logRelative p'| < |logRelative p - logRelative p'| / 3 := by
    linarith only [modulus_lt_linear (q := 2) (by norm_num) hs]
  refine ⟨hbound, ?_, fun h ↦ hbound.trans_lt (hstrict (abs_pos.mpr (sub_ne_zero.mpr h)))⟩
  rcases (abs_nonneg (logRelative p - logRelative p')).eq_or_lt with hzero | hpos
  · rw [← hzero, modulus_zero, zero_div]
  · exact (hstrict hpos).le

/-- The linear matrix estimate on its own gives the one-third bound. -/
example {p p' : Fin 2 → ℝ} (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) :
    |logRelative (basketPrice p) - logRelative (basketPrice p')| ≤
      (2 - 1) / (2 + 1) * |logRelative p - logRelative p'| := by
  simpa only [Pi.sub_def, spread_neg_log_sub hp hp', spread_log_mulVec_tradeWeight_sub hp hp']
    using spread_logMulVec_sub_le_linear tradeWeight_pos (by norm_num) crossRatioBound_tradeWeight
      (fun i ↦ -Real.log (p i)) (fun i ↦ -Real.log (p' i))

/-- If the relative producer price is the same in two profiles, so is the relative basket price. The
profiles themselves may differ by a common factor. -/
theorem logRelative_basketPrice_eq_of_eq {p p' : Fin 2 → ℝ} (hp : ∀ i, 0 < p i)
    (hp' : ∀ i, 0 < p' i) (h : logRelative p = logRelative p') :
    logRelative (basketPrice p) = logRelative (basketPrice p') := by
  have hbound := (basketPrice_passThrough hp hp').1
  rw [h, sub_self, abs_zero, modulus_zero] at hbound
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hbound (abs_nonneg _)))

/-- Doubling the relative producer price moves the log relative basket price by strictly less than
`log 2 / 3`. -/
example : |logRelative (basketPrice ![2, 1]) - logRelative (basketPrice ![1, 1])| <
    Real.log 2 / 3 := by
  have hp : ∀ i, 0 < (![2, 1] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  have hp' : ∀ i, 0 < (![1, 1] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : logRelative ![2, 1] ≠ logRelative ![1, 1] := by
    simpa [logRelative] using hlog.ne'
  simpa [logRelative, abs_of_pos hlog] using (basketPrice_passThrough hp hp').2.2 h

/-- Doubling both producer prices leaves the relative basket price unchanged. -/
example : logRelative (basketPrice ![2, 2]) = logRelative (basketPrice ![1, 1]) := by
  apply logRelative_basketPrice_eq_of_eq
  · intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i <;> norm_num
  · norm_num [logRelative]

/-! ## The closed form and its slope at equal producer prices -/

/-- The log relative basket price as a function of the log relative producer price `x`. -/
def logRelativeBasketPrice (x : ℝ) : ℝ :=
  Real.log ((2 * Real.exp x + 1) / (Real.exp x + 2))

/-- Direct computation of the log relative basket price, without the contraction theorem. -/
theorem logRelative_basketPrice_eq {p : Fin 2 → ℝ} (hp : ∀ i, 0 < p i) :
    logRelative (basketPrice p) = logRelativeBasketPrice (logRelative p) := by
  have h₀ := hp 0
  have h₁ := hp 1
  unfold logRelative logRelativeBasketPrice
  rw [Real.exp_log (div_pos h₀ h₁)]
  congr 1
  norm_num [basketPrice, Fin.sum_univ_two, shippingCost]
  field_simp
  ring

/-- At equal producer prices the marginal pass-through is `2 / 3 - 1 / 3 = 1 / 3`, the coefficient
in the linear bound. -/
theorem hasDerivAt_logRelativeBasketPrice_zero : HasDerivAt logRelativeBasketPrice (1 / 3) 0 := by
  have hexp := Real.hasDerivAt_exp 0
  have hnum := (hexp.const_mul 2).add_const 1
  have hden := hexp.add_const 2
  have h := (hnum.div hden (by norm_num)).log (by norm_num)
  change HasDerivAt logRelativeBasketPrice _ 0 at h
  convert h using 1
  norm_num

end MathEconLibExamples.PriceIndex.TwoRegionCES
