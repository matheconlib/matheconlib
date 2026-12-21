/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Quistorff
-/
module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Bilateral price and quantity indices

The bilateral indices in this module are defined for finite goods types. Their formulas use
Mathlib's `dotProduct`; positive expenditures are hypotheses of the reversal tests rather than
restrictions on the individual prices or quantities.
-/

@[expose] public section

set_option autoImplicit false

namespace MathEconLib.IndexNumber

private theorem div_mul_div_chain {a b c : ℝ} (hb : b ≠ 0) :
    b / a * (c / b) = c / a := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  calc
    b * a⁻¹ * (c * b⁻¹) = c * (b * b⁻¹) * a⁻¹ := by ring
    _ = c * a⁻¹ := by simp [hb]
    _ = c / a := by rw [div_eq_mul_inv]

/-- A function assigning an expenditure to two price and two quantity vectors. -/
abbrev BilateralIndex (ι : Type*) := (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → ℝ

/-- The expenditure of bundle `q` at prices `p`. -/
def expenditure {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  dotProduct p q

/-- The four expenditures associated with two price and quantity vectors are positive. -/
def PositiveExpenditures {ι : Type*} [Fintype ι]
    (p₀ p₁ q₀ q₁ : ι → ℝ) : Prop :=
  0 < expenditure p₀ q₀ ∧ 0 < expenditure p₀ q₁ ∧
    0 < expenditure p₁ q₀ ∧ 0 < expenditure p₁ q₁

/-- The Laspeyres price index, using the base-period quantity vector. -/
noncomputable def priceLaspeyres {ι : Type*} [Fintype ι] :
    BilateralIndex ι :=
  fun p₀ p₁ q₀ _q₁ => expenditure p₁ q₀ / expenditure p₀ q₀

/-- The Paasche price index, using the current-period quantity vector. -/
noncomputable def pricePaasche {ι : Type*} [Fintype ι] :
    BilateralIndex ι :=
  fun p₀ p₁ _q₀ q₁ => expenditure p₁ q₁ / expenditure p₀ q₁

/-- The Fisher price index, the geometric mean of Laspeyres and Paasche. -/
noncomputable def priceFisher {ι : Type*} [Fintype ι] :
    BilateralIndex ι :=
  fun p₀ p₁ q₀ q₁ => Real.sqrt (priceLaspeyres p₀ p₁ q₀ q₁ *
    pricePaasche p₀ p₁ q₀ q₁)

/-- The Laspeyres quantity index, valued at base-period prices. -/
noncomputable def quantityLaspeyres {ι : Type*} [Fintype ι] :
    BilateralIndex ι :=
  fun p₀ _p₁ q₀ q₁ => expenditure p₀ q₁ / expenditure p₀ q₀

/-- The Paasche quantity index, valued at current-period prices. -/
noncomputable def quantityPaasche {ι : Type*} [Fintype ι] :
    BilateralIndex ι :=
  fun _p₀ p₁ q₀ q₁ => expenditure p₁ q₁ / expenditure p₁ q₀

/-- The Fisher quantity index, the geometric mean of Laspeyres and Paasche. -/
noncomputable def quantityFisher {ι : Type*} [Fintype ι] :
    BilateralIndex ι :=
  fun p₀ p₁ q₀ q₁ => Real.sqrt (quantityLaspeyres p₀ p₁ q₀ q₁ *
    quantityPaasche p₀ p₁ q₀ q₁)

/-- Both component price indices are positive when the relevant expenditures are positive. -/
theorem priceComponents_pos {ι : Type*} [Fintype ι]
    (p₀ p₁ q₀ q₁ : ι → ℝ) (h : PositiveExpenditures p₀ p₁ q₀ q₁) :
    0 < priceLaspeyres p₀ p₁ q₀ q₁ ∧ 0 < pricePaasche p₀ p₁ q₀ q₁ := by
  constructor
  · unfold priceLaspeyres
    exact div_pos h.2.2.1 h.1
  · unfold pricePaasche
    exact div_pos h.2.2.2 h.2.1

/-- Both component quantity indices are positive when the relevant expenditures are positive. -/
theorem quantityComponents_pos {ι : Type*} [Fintype ι]
    (p₀ p₁ q₀ q₁ : ι → ℝ) (h : PositiveExpenditures p₀ p₁ q₀ q₁) :
    0 < quantityLaspeyres p₀ p₁ q₀ q₁ ∧
      0 < quantityPaasche p₀ p₁ q₀ q₁ := by
  constructor
  · unfold quantityLaspeyres
    exact div_pos h.2.1 h.1
  · unfold quantityPaasche
    exact div_pos h.2.2.2 h.2.2.1

/-- Fisher price and quantity indices are positive when all four expenditures are positive. -/
theorem fisherIndices_pos {ι : Type*} [Fintype ι]
    (p₀ p₁ q₀ q₁ : ι → ℝ) (h : PositiveExpenditures p₀ p₁ q₀ q₁) :
    0 < priceFisher p₀ p₁ q₀ q₁ ∧ 0 < quantityFisher p₀ p₁ q₀ q₁ := by
  rcases priceComponents_pos p₀ p₁ q₀ q₁ h with ⟨hPL, hPP⟩
  rcases quantityComponents_pos p₀ p₁ q₀ q₁ h with ⟨hQL, hQP⟩
  constructor
  · unfold priceFisher
    positivity
  · unfold quantityFisher
    positivity

/-- The price time-reversal test: reversing both periods reciprocates the index. -/
def PriceTimeReversal {ι : Type*} [Fintype ι] (P : BilateralIndex ι) : Prop :=
  ∀ p₀ p₁ q₀ q₁, PositiveExpenditures p₀ p₁ q₀ q₁ →
    P p₀ p₁ q₀ q₁ * P p₁ p₀ q₁ q₀ = 1

/-- The quantity time-reversal test: reversing both periods reciprocates the index. -/
def QuantityTimeReversal {ι : Type*} [Fintype ι] (Q : BilateralIndex ι) : Prop :=
  ∀ p₀ p₁ q₀ q₁, PositiveExpenditures p₀ p₁ q₀ q₁ →
    Q p₀ p₁ q₀ q₁ * Q p₁ p₀ q₁ q₀ = 1

/-- The factor-reversal test: price and quantity indices recover the expenditure ratio. -/
def FactorReversal {ι : Type*} [Fintype ι]
    (P Q : BilateralIndex ι) : Prop :=
  ∀ p₀ p₁ q₀ q₁, PositiveExpenditures p₀ p₁ q₀ q₁ →
    P p₀ p₁ q₀ q₁ * Q p₀ p₁ q₀ q₁ =
      expenditure p₁ q₁ / expenditure p₀ q₀

theorem priceLaspeyresPaasche_reverse {ι : Type*} [Fintype ι]
    (p₀ p₁ q₀ q₁ : ι → ℝ) (h : PositiveExpenditures p₀ p₁ q₀ q₁) :
    priceLaspeyres p₀ p₁ q₀ q₁ * pricePaasche p₁ p₀ q₁ q₀ = 1 := by
  change expenditure p₁ q₀ / expenditure p₀ q₀ *
    (expenditure p₀ q₀ / expenditure p₁ q₀) = 1
  calc
    _ = expenditure p₀ q₀ / expenditure p₀ q₀ :=
      div_mul_div_chain (ne_of_gt h.2.2.1)
    _ = 1 := div_self (ne_of_gt h.1)

theorem quantityLaspeyresPaasche_reverse {ι : Type*} [Fintype ι]
    (p₀ p₁ q₀ q₁ : ι → ℝ) (h : PositiveExpenditures p₀ p₁ q₀ q₁) :
    quantityLaspeyres p₀ p₁ q₀ q₁ * quantityPaasche p₁ p₀ q₁ q₀ = 1 := by
  change expenditure p₀ q₁ / expenditure p₀ q₀ *
    (expenditure p₀ q₀ / expenditure p₀ q₁) = 1
  calc
    _ = expenditure p₀ q₀ / expenditure p₀ q₀ :=
      div_mul_div_chain (ne_of_gt h.2.1)
    _ = 1 := div_self (ne_of_gt h.1)

theorem priceLaspeyres_quantityPaasche_factor {ι : Type*} [Fintype ι]
    (p₀ p₁ q₀ q₁ : ι → ℝ) (h : PositiveExpenditures p₀ p₁ q₀ q₁) :
    priceLaspeyres p₀ p₁ q₀ q₁ * quantityPaasche p₀ p₁ q₀ q₁ =
      expenditure p₁ q₁ / expenditure p₀ q₀ := by
  change expenditure p₁ q₀ / expenditure p₀ q₀ *
    (expenditure p₁ q₁ / expenditure p₁ q₀) =
      expenditure p₁ q₁ / expenditure p₀ q₀
  exact div_mul_div_chain (ne_of_gt h.2.2.1)

theorem pricePaasche_quantityLaspeyres_factor {ι : Type*} [Fintype ι]
    (p₀ p₁ q₀ q₁ : ι → ℝ) (h : PositiveExpenditures p₀ p₁ q₀ q₁) :
    pricePaasche p₀ p₁ q₀ q₁ * quantityLaspeyres p₀ p₁ q₀ q₁ =
      expenditure p₁ q₁ / expenditure p₀ q₀ := by
  change expenditure p₁ q₁ / expenditure p₀ q₁ *
    (expenditure p₀ q₁ / expenditure p₀ q₀) =
      expenditure p₁ q₁ / expenditure p₀ q₀
  calc
    _ = expenditure p₀ q₁ / expenditure p₀ q₀ *
        (expenditure p₁ q₁ / expenditure p₀ q₁) := by ring
    _ = _ := div_mul_div_chain (ne_of_gt h.2.1)

theorem priceFisher_time_reversal {ι : Type*} [Fintype ι]
    (p₀ p₁ q₀ q₁ : ι → ℝ) (h : PositiveExpenditures p₀ p₁ q₀ q₁) :
    priceFisher p₀ p₁ q₀ q₁ * priceFisher p₁ p₀ q₁ q₀ = 1 := by
  have hrev : PositiveExpenditures p₁ p₀ q₁ q₀ :=
    ⟨h.2.2.2, h.2.2.1, h.2.1, h.1⟩
  have hcross₀ := priceLaspeyresPaasche_reverse p₀ p₁ q₀ q₁ h
  have hcross₁ := priceLaspeyresPaasche_reverse p₁ p₀ q₁ q₀ hrev
  have hL : 0 < priceLaspeyres p₀ p₁ q₀ q₁ := by
    unfold priceLaspeyres
    exact div_pos h.2.2.1 h.1
  have hP : 0 < pricePaasche p₀ p₁ q₀ q₁ := by
    unfold pricePaasche
    exact div_pos h.2.2.2 h.2.1
  unfold priceFisher
  rw [← Real.sqrt_mul (mul_nonneg hL.le hP.le)]
  have hrad :
      (priceLaspeyres p₀ p₁ q₀ q₁ * pricePaasche p₀ p₁ q₀ q₁) *
        (priceLaspeyres p₁ p₀ q₁ q₀ * pricePaasche p₁ p₀ q₁ q₀) = 1 := by
    calc
      _ = (priceLaspeyres p₀ p₁ q₀ q₁ * pricePaasche p₁ p₀ q₁ q₀) *
          (priceLaspeyres p₁ p₀ q₁ q₀ * pricePaasche p₀ p₁ q₀ q₁) := by ring
      _ = 1 := by rw [hcross₀, hcross₁]; norm_num
  rw [hrad]
  norm_num

theorem quantityFisher_time_reversal {ι : Type*} [Fintype ι]
    (p₀ p₁ q₀ q₁ : ι → ℝ) (h : PositiveExpenditures p₀ p₁ q₀ q₁) :
    quantityFisher p₀ p₁ q₀ q₁ * quantityFisher p₁ p₀ q₁ q₀ = 1 := by
  have hrev : PositiveExpenditures p₁ p₀ q₁ q₀ :=
    ⟨h.2.2.2, h.2.2.1, h.2.1, h.1⟩
  have hcross₀ := quantityLaspeyresPaasche_reverse p₀ p₁ q₀ q₁ h
  have hcross₁ := quantityLaspeyresPaasche_reverse p₁ p₀ q₁ q₀ hrev
  have hL : 0 < quantityLaspeyres p₀ p₁ q₀ q₁ := by
    unfold quantityLaspeyres
    exact div_pos h.2.1 h.1
  have hP : 0 < quantityPaasche p₀ p₁ q₀ q₁ := by
    unfold quantityPaasche
    exact div_pos h.2.2.2 h.2.2.1
  unfold quantityFisher
  rw [← Real.sqrt_mul (mul_nonneg hL.le hP.le)]
  have hrad :
      (quantityLaspeyres p₀ p₁ q₀ q₁ * quantityPaasche p₀ p₁ q₀ q₁) *
        (quantityLaspeyres p₁ p₀ q₁ q₀ * quantityPaasche p₁ p₀ q₁ q₀) = 1 := by
    calc
      _ = (quantityLaspeyres p₀ p₁ q₀ q₁ *
            quantityPaasche p₁ p₀ q₁ q₀) *
          (quantityLaspeyres p₁ p₀ q₁ q₀ *
            quantityPaasche p₀ p₁ q₀ q₁) := by ring
      _ = 1 := by rw [hcross₀, hcross₁]; norm_num
  rw [hrad]
  norm_num

theorem fisher_factor_reversal {ι : Type*} [Fintype ι]
    (p₀ p₁ q₀ q₁ : ι → ℝ) (h : PositiveExpenditures p₀ p₁ q₀ q₁) :
    priceFisher p₀ p₁ q₀ q₁ * quantityFisher p₀ p₁ q₀ q₁ =
      expenditure p₁ q₁ / expenditure p₀ q₀ := by
  have hL : 0 < priceLaspeyres p₀ p₁ q₀ q₁ := by
    unfold priceLaspeyres
    exact div_pos h.2.2.1 h.1
  have hP : 0 < pricePaasche p₀ p₁ q₀ q₁ := by
    unfold pricePaasche
    exact div_pos h.2.2.2 h.2.1
  unfold priceFisher quantityFisher
  rw [← Real.sqrt_mul (mul_nonneg hL.le hP.le)]
  have hrad :
      (priceLaspeyres p₀ p₁ q₀ q₁ * pricePaasche p₀ p₁ q₀ q₁) *
        (quantityLaspeyres p₀ p₁ q₀ q₁ * quantityPaasche p₀ p₁ q₀ q₁) =
          (expenditure p₁ q₁ / expenditure p₀ q₀) ^ 2 := by
    calc
      _ = (priceLaspeyres p₀ p₁ q₀ q₁ * quantityPaasche p₀ p₁ q₀ q₁) *
          (pricePaasche p₀ p₁ q₀ q₁ * quantityLaspeyres p₀ p₁ q₀ q₁) := by ring
      _ = (expenditure p₁ q₁ / expenditure p₀ q₀) *
          (expenditure p₁ q₁ / expenditure p₀ q₀) := by
        rw [priceLaspeyres_quantityPaasche_factor p₀ p₁ q₀ q₁ h,
          pricePaasche_quantityLaspeyres_factor p₀ p₁ q₀ q₁ h]
      _ = _ := by rw [pow_two]
  rw [hrad, Real.sqrt_sq_eq_abs, abs_of_pos (div_pos h.2.2.2 h.1)]

theorem priceFisher_satisfies_time_reversal {ι : Type*} [Fintype ι] :
    PriceTimeReversal (priceFisher : BilateralIndex ι) := by
  intro p₀ p₁ q₀ q₁ h
  exact priceFisher_time_reversal p₀ p₁ q₀ q₁ h

theorem quantityFisher_satisfies_time_reversal {ι : Type*} [Fintype ι] :
    QuantityTimeReversal (quantityFisher : BilateralIndex ι) := by
  intro p₀ p₁ q₀ q₁ h
  exact quantityFisher_time_reversal p₀ p₁ q₀ q₁ h

theorem fisher_satisfies_factor_reversal {ι : Type*} [Fintype ι] :
    FactorReversal (priceFisher : BilateralIndex ι) quantityFisher := by
  intro p₀ p₁ q₀ q₁ h
  exact fisher_factor_reversal p₀ p₁ q₀ q₁ h

end MathEconLib.IndexNumber
