/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module
public import MathEconLibExamples.Trade.HatAlgebra
import Mathlib.Tactic

/-! # Real income and the domestic expenditure share

For the symmetric CES model with `a = σ - 1 > 0`, the price index is
`cesDenominator ^ (-1 / a)` and real income is nominal endowment income
divided by that index. Holding quantities, taste weights, and domestic kernel
entries fixed, its log change equals minus the domestic-share log change
divided by `a`. The displayed identity is algebraic even without clearing or
symmetry; its expenditure-share and welfare interpretation uses the CES model
and destination-denominator convention established in `Armington`.

The domestic-share formula is the fixed endowment CES case of the sufficient
statistics relationship in Costas Arkolakis, Arnaud Costinot, and Andrés
Rodríguez-Clare (2012), *New Trade Models, Same Old Gains?*,
*American Economic Review* **102**(1), 94–130,
[DOI: 10.1257/aer.102.1.94](https://doi.org/10.1257/aer.102.1.94).
This module proves the stated accounting formulas for its definitions.
-/
@[expose] public section
noncomputable section
namespace MathEconLib.Examples.Trade
variable {I : Type*} [Fintype I]
/-- Log nominal endowment income minus the CES log price index. -/
def logRealIncome (a : ℝ) (q w : I → ℝ) (K : I → I → ℝ) (v : I → ℝ) (i : I) : ℝ :=
  Real.log (endowmentIncome q v i) + Real.log (cesDenominator a w K v i) / a

/-- Domestic expenditure as a share of nominal endowment income. -/
def domesticShare (a : ℝ) (q w : I → ℝ) (K : I → I → ℝ) (v : I → ℝ) (i : I) : ℝ :=
  CESDemand a q w K v i i / endowmentIncome q v i

variable [Nonempty I]
omit [Fintype I] [Nonempty I] in
private theorem log_income {q : I → ℝ} (hq : ∀ i, 0 < q i) (v : I → ℝ) (i : I) :
    Real.log (endowmentIncome q v i) = Real.log (q i) + v i := by
  rw [endowmentIncome, Real.log_mul (hq i).ne' (Real.exp_ne_zero _), Real.log_exp]

/-- A formula valid without imposing equilibrium or kernel symmetry. -/
theorem log_domesticShare {a : ℝ} {q w : I → ℝ} {K : I → I → ℝ}
    (hq : ∀ i, 0 < q i) (hw : ∀ i, 0 < w i) (hk : ∀ i j, 0 < K i j)
    (v : I → ℝ) (i : I) :
    Real.log (domesticShare a q w K v i) = Real.log (w i) - a*v i +
      Real.log (K i i) - Real.log (cesDenominator a w K v i) := by
  have hi : 0 < endowmentIncome q v i := mul_pos (hq i) (Real.exp_pos _)
  have hd := cesDenominator_pos (a := a) hw hk v i
  have ht : 0 < cesWeight a w v i := mul_pos (hw i) (Real.exp_pos _)
  have he : domesticShare a q w K v i = cesWeight a w v i * K i i /
      cesDenominator a w K v i := by
    dsimp [domesticShare, CESDemand]
    field_simp [hi.ne', hd.ne']
  rw [he, Real.log_div (mul_pos ht (hk i i)).ne' hd.ne',
    Real.log_mul ht.ne' (hk i i).ne', cesWeight,
    Real.log_mul (hw i).ne' (Real.exp_ne_zero _), Real.log_exp]
  ring

/-- With fixed endowments, tastes, and domestic kernel entries, log real-income
changes equal minus the domestic-share log change divided by `σ - 1`.
The algebraic identity requires neither clearing nor symmetry. -/
theorem logRealIncome_change_domesticShare {a : ℝ} {q w : I → ℝ}
    {K K' : I → I → ℝ} (ha : 0 < a) (hq : ∀ i, 0 < q i)
    (hw : ∀ i, 0 < w i) (hk : ∀ i j, 0 < K i j) (hk' : ∀ i j, 0 < K' i j)
    (hdiag : ∀ i, K' i i = K i i) (v v' : I → ℝ) (i : I) :
    logRealIncome a q w K' v' i - logRealIncome a q w K v i =
      -(Real.log (domesticShare a q w K' v' i) - Real.log (domesticShare a q w K v i)) / a := by
  rw [logRealIncome, logRealIncome, log_income hq, log_income hq,
    log_domesticShare hq hw hk', log_domesticShare hq hw hk, hdiag]
  field_simp
  ring

private theorem log_denominator_of_priceSystem {a : ℝ} {q w : I → ℝ}
    {K : I → I → ℝ} (hq : ∀ i, 0 < q i) (hw : ∀ i, 0 < w i)
    (hk : ∀ i j, 0 < K i j) {v : I → ℝ}
    (hv : PriceSystem a (endowmentCoefficients q w K) v) (i : I) :
    Real.log (cesDenominator a w K v i) = Real.log (q i) - Real.log (w i) + (a+1)*v i := by
  have h := congrArg Real.log (priceSystem_income_identity hq hv i)
  rw [log_income hq] at h
  rw [cesWeight, Real.log_mul (mul_pos (hw i) (Real.exp_pos _)).ne'
    (cesDenominator_pos (a := a) hw hk v i).ne',
    Real.log_mul (hw i).ne' (Real.exp_ne_zero _), Real.log_exp] at h
  linarith

/-- Under the existing equilibrium price normalization, the log real-income
change is `(1 + (a + 1) / a)` times the log nominal-price change.
This comparison uses the same canonical normalization in both systems.
The CES economic interpretation requires `a > 0`. -/
theorem logRealIncome_change_of_priceSystems {a : ℝ} {q w : I → ℝ}
    {K K' : I → I → ℝ} (hq : ∀ i, 0 < q i)
    (hw : ∀ i, 0 < w i) (hk : ∀ i j, 0 < K i j) (hk' : ∀ i j, 0 < K' i j)
    {v v' : I → ℝ}
    (hv : PriceSystem a (endowmentCoefficients q w K) v)
    (hv' : PriceSystem a (endowmentCoefficients q w K') v') (i : I) :
    logRealIncome a q w K' v' i - logRealIncome a q w K v i =
      (1+(a+1)/a)*(v' i-v i) := by
  rw [logRealIncome, logRealIncome, log_income hq, log_income hq,
    log_denominator_of_priceSystem hq hw hk' hv', log_denominator_of_priceSystem hq hw hk hv]
  ring
end MathEconLib.Examples.Trade
