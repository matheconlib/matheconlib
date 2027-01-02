/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module
public import MathEconLibExamples.Trade.Resistance
public import MathEconLibExamples.Trade.PriceAdjustment
import Mathlib.Tactic

/-! # Symmetric-kernel CES endowment market clearing

Each origin owns a fixed positive quantity `q i` of its differentiated good.
At log producer prices `v`, income is `q i * exp (v i)` and expenditure equals
income. For elasticity `σ = a + 1 > 1`, the positive weight `w i` enters the
CES expenditure share as `w i * exp (-a * v i)`. With iceberg costs `τ`, the
trade kernel is `K i j = τ i j ^ (-a)`. Here `K` is taken directly as a positive
matrix; symmetry makes its row-indexed denominator the destination's CES sum.

`CESDemand` is bilateral spending, indexed by origin then destination.
The theorem establishes existence and uniqueness of the normalized price
system together with clearing value margins. `Numeraire` proves that every
clearing price vector differs from that solution by a common log-price shift.
Endowments are fixed quantities, while nominal incomes adjust with prices;
production, entry, and trade deficits are outside this closure.

The differentiated-good CES interpretation follows Paul S. Armington (1969),
*A Theory of Demand for Products Distinguished by Place of Production*,
*IMF Staff Papers* **16**(1), 159–178,
[DOI: 10.2307/3866403](https://doi.org/10.2307/3866403).
The positive symmetric kernel and the normalization are restrictions of this example.
-/
@[expose] public section
noncomputable section
namespace MathEconLib.Examples.Trade
variable {I : Type*} [Fintype I]

/-- Origin's taste and producer-price contribution to its CES expenditure weight. -/
def cesWeight (a : ℝ) (w v : I → ℝ) (i : I) : ℝ := w i * Real.exp (-a*v i)
/-- Nominal income from selling the fixed endowment at its producer price. -/
def endowmentIncome (q v : I → ℝ) (i : I) : ℝ := q i * Real.exp (v i)
/-- The row-indexed CES sum; symmetry identifies it with a destination's denominator. -/
def cesDenominator (a : ℝ) (w : I → ℝ) (K : I → I → ℝ) (v : I → ℝ) (i : I) : ℝ :=
  ∑ j, K i j * cesWeight a w v j

/-- Spending on origin `i` by destination `j` in the positive symmetric-kernel model,
with income equal to endowment revenue. Symmetry identifies the row-indexed denominator
with destination `j`'s CES sum. -/
def CESDemand (a : ℝ) (q w : I → ℝ) (K : I → I → ℝ) (v : I → ℝ) (i j : I) : ℝ :=
  endowmentIncome q v j * cesWeight a w v i * K i j / cesDenominator a w K v j

/-- Coefficients of the normalized price system for the fixed endowment economy. -/
def endowmentCoefficients (q w : I → ℝ) (K : I → I → ℝ) (i j : I) : ℝ :=
  w i / q i * K i j * w j

theorem cesDenominator_pos [Nonempty I] {a : ℝ} {w : I → ℝ} {K : I → I → ℝ}
    (hw : ∀ i, 0 < w i) (hK : ∀ i j, 0 < K i j) (v : I → ℝ) (i : I) :
    0 < cesDenominator a w K v i := by
  exact Finset.sum_pos (fun j _ => mul_pos (hK i j)
    (mul_pos (hw j) (Real.exp_pos _))) Finset.univ_nonempty

theorem priceSystem_income_identity {a : ℝ} {q w : I → ℝ} {K : I → I → ℝ}
    (hq : ∀ i, 0 < q i) {v : I → ℝ}
    (hv : PriceSystem a (endowmentCoefficients q w K) v) (i : I) :
    endowmentIncome q v i = cesWeight a w v i * cesDenominator a w K v i := by
  have hs : (∑ j, endowmentCoefficients q w K i j * Real.exp (-a*v j)) =
      w i / q i * cesDenominator a w K v i := by
    rw [cesDenominator, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [endowmentCoefficients, cesWeight]
    ring
  have he := hv i
  rw [hs, div_mul_eq_mul_div, eq_div_iff (ne_of_gt (hq i))] at he
  have hx : Real.exp (v i) = Real.exp ((a+1)*v i) * Real.exp (-a*v i) := by
    rw [← Real.exp_add]
    congr 1
    ring
  dsimp [endowmentIncome, cesWeight]
  rw [hx]
  nlinarith [congrArg (fun x : ℝ => x * Real.exp (-a*v i)) he]

theorem CESDemand_eq_symmetric [Nonempty I] {a : ℝ} {q w : I → ℝ} {K : I → I → ℝ}
    (hq : ∀ i, 0 < q i) (hw : ∀ i, 0 < w i) (hK : ∀ i j, 0 < K i j)
    {v : I → ℝ} (hv : PriceSystem a (endowmentCoefficients q w K) v) (i j : I) :
    CESDemand a q w K v i j = cesWeight a w v i * cesWeight a w v j * K i j := by
  rw [CESDemand, priceSystem_income_identity hq hv j]
  field_simp [ne_of_gt (cesDenominator_pos hw hK v j)]

theorem priceSystem_margins [Nonempty I] {a : ℝ} {q w : I → ℝ} {K : I → I → ℝ}
    (hq : ∀ i, 0 < q i) (hw : ∀ i, 0 < w i) (hK : ∀ i j, 0 < K i j)
    (hsym : ∀ i j, K i j = K j i) {v : I → ℝ}
    (hv : PriceSystem a (endowmentCoefficients q w K) v) :
    Margins (CESDemand a q w K v) (endowmentIncome q v) (endowmentIncome q v) := by
  have hr (i : I) : (∑ j, CESDemand a q w K v i j) = endowmentIncome q v i := by
    rw [priceSystem_income_identity hq hv i, cesDenominator, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [CESDemand_eq_symmetric hq hw hK hv]
    ring
  refine ⟨hr, ?_⟩
  intro j
  rw [← hr j]
  apply Finset.sum_congr rfl
  intro i _
  rw [CESDemand_eq_symmetric hq hw hK hv, CESDemand_eq_symmetric hq hw hK hv, hsym i j]
  ring

theorem existsUnique_endowmentEquilibrium [Nonempty I] {a : ℝ} {q w : I → ℝ}
    {K : I → I → ℝ} (ha : 0 < a) (hq : ∀ i, 0 < q i) (hw : ∀ i, 0 < w i)
    (hK : ∀ i j, 0 < K i j) (hsym : ∀ i j, K i j = K j i) :
    ∃! v, PriceSystem a (endowmentCoefficients q w K) v ∧
      Margins (CESDemand a q w K v) (endowmentIncome q v) (endowmentIncome q v) := by
  have hA (i j : I) : 0 < endowmentCoefficients q w K i j :=
    mul_pos (mul_pos (div_pos (hw i) (hq i)) (hK i j)) (hw j)
  obtain ⟨v, hv, hu⟩ := existsUnique_priceSystem ha hA
  exact ⟨v, ⟨hv, priceSystem_margins hq hw hK hsym hv⟩, fun z hz => hu z hz.1⟩

end MathEconLib.Examples.Trade
