/-
Copyright (c) 2026 Feng Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Feng Lin
-/
module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Trade equations

Origins `I` and destinations `J` can be different sets, and each has its own measure, `μI` and `μJ`.
A trade kernel `K i j ≥ 0` describes how readily destination `j` buys from origin `i`; zero means
that `j` buys nothing from `i`. Origins have producer prices `p i` and incomes `Y i`, destinations
have price indices `P j` and expenditures `E j`, and `ϕ` is the demand elasticity. The three
equations are

* price index: `P j ^ (-ϕ) = ∫ i, K i j * p i ^ (-ϕ) ∂μI`, integrating over origins `i`;
* demand: `X i j = K i j * p i ^ (-ϕ) * P j ^ ϕ * E j`, the sales from `i` to `j`;
* income: `Y i = ∫ j, X i j ∂μJ`, integrating over destinations `j`.

Incomes, expenditures, and sales are densities relative to these measures, and the equations hold
at every location, not only almost everywhere. Lean assigns the value zero to the integral of a
function that is not integrable; positive price indices and incomes rule out this case. The
elasticity satisfies `ϕ ≠ 0` and may have either sign.

## Main results

* `TradeEquations.price_index_eq`: the price index equation solved for `P j`.
* `TradeEquations.integral_sales_eq_expenditure`: purchases at each destination add up to its
  expenditure.
* `TradeEquations.total_income_eq_total_expenditure`: for s-finite measures and integrable
  expenditure, world income equals world expenditure.
* `tradeEquations_iff_priceEquations` and `priceEquations_iff`: eliminating sales leaves equations
  in the prices.
* `priceEquations_smul_income_iff`: multiplying all incomes and expenditures by a positive factor
  leaves the price solutions unchanged.

Supply, balanced trade, and the existence or uniqueness of prices are not covered.

## References

Treb Allen, Costas Arkolakis, and Yuta Takahashi (2020), *Universal Gravity*,
*Journal of Political Economy* **128**(2), 393–433.
[DOI: 10.1086/704385](https://doi.org/10.1086/704385). Section II, equation (1), motivates these
equations; here income and expenditure are separate, the kernel may be zero, and locations carry
general measures.

Keith Head and Thierry Mayer (2014), *Gravity Equations: Workhorse, Toolkit, and Cookbook*,
*Handbook of International Economics* **4**, 131–195.
[DOI: 10.1016/B978-0-444-54314-1.00003-3](https://doi.org/10.1016/B978-0-444-54314-1.00003-3).
With finitely many locations and counting measure, the equations are structural gravity
(Definition 2), where one bilateral term combines trade costs with their elasticity.
-/

@[expose] public section

open MeasureTheory

namespace MathEconLib.Spatial.Gravity

/-- A nonnegative, jointly measurable trade kernel between origins `I` and destinations `J`.
`K i j = 0` means that `j` buys nothing from `i`. -/
structure TradeKernel (I J : Type*) [MeasurableSpace I] [MeasurableSpace J] where
  /-- The kernel value for origin `i` and destination `j`. -/
  toFun : I → J → ℝ
  /-- The kernel is nonnegative. -/
  nonneg : ∀ i j, 0 ≤ toFun i j
  /-- The kernel is jointly measurable in origin and destination. -/
  measurable : Measurable (Function.uncurry toFun)

/-- Positive, finite, jointly measurable trade costs. Delivering one unit from `i` to `j` takes
`τ i j` units at the origin. -/
structure TradeCosts (I J : Type*) [MeasurableSpace I] [MeasurableSpace J] where
  /-- The units needed at origin `i` to deliver one unit to destination `j`. -/
  toFun : I → J → ℝ
  /-- Trade costs are positive. -/
  pos : ∀ i j, 0 < toFun i j
  /-- Trade costs are jointly measurable in origin and destination. -/
  measurable : Measurable (Function.uncurry toFun)

variable {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]

instance : FunLike (TradeKernel I J) I (J → ℝ) where
  coe := TradeKernel.toFun
  coe_injective := by
    rintro ⟨f, _, _⟩ ⟨g, _, _⟩ h
    simpa using h

instance : FunLike (TradeCosts I J) I (J → ℝ) where
  coe := TradeCosts.toFun
  coe_injective := by
    rintro ⟨f, _, _⟩ ⟨g, _, _⟩ h
    simpa using h

/-- The trade kernel `τ i j ^ (-ϕ)` implied by trade costs. It is strictly positive. -/
noncomputable def TradeCosts.kernel (τ : TradeCosts I J) (ϕ : ℝ) : TradeKernel I J :=
  ⟨fun i j => τ i j ^ (-ϕ), fun i j => (Real.rpow_pos_of_pos (τ.pos i j) _).le,
    τ.measurable.pow_const _⟩

/-- Sales from origin `i` to destination `j` at producer prices `p`, price indices `P`, and
expenditures `E`. -/
noncomputable def sales (K : TradeKernel I J) (ϕ : ℝ) (p : I → ℝ) (P E : J → ℝ)
    (i : I) (j : J) : ℝ :=
  K i j * p i ^ (-ϕ) * P j ^ ϕ * E j

/-- With trade costs, demand depends on the delivered price `τ i j * p i`. -/
theorem TradeCosts.kernel_mul_price_rpow (τ : TradeCosts I J) (ϕ : ℝ) {p : I → ℝ} {i : I}
    (hp : 0 ≤ p i) (j : J) : τ.kernel ϕ i j * p i ^ (-ϕ) = (τ i j * p i) ^ (-ϕ) :=
  (Real.mul_rpow (τ.pos i j).le hp).symm

/-- Producer prices `p`, price indices `P`, incomes `Y`, expenditures `E`, and sales `X` satisfy the
price index, demand, and income equations. Prices, incomes, and expenditures are positive and
measurable, and the demand elasticity `ϕ` is nonzero. Producer prices and incomes belong to origins,
and price indices and expenditures belong to destinations. -/
structure TradeEquations (μI : Measure I) (μJ : Measure J) (K : TradeKernel I J) (ϕ : ℝ)
    (p : I → ℝ) (P : J → ℝ) (Y : I → ℝ) (E : J → ℝ) (X : I → J → ℝ) : Prop where
  /-- The demand elasticity is nonzero, so the price index equation determines `P`. -/
  elasticity_ne_zero : ϕ ≠ 0
  /-- Producer prices are positive. -/
  p_pos : ∀ i, 0 < p i
  /-- Price indices are positive. -/
  P_pos : ∀ j, 0 < P j
  /-- Incomes are positive. -/
  Y_pos : ∀ i, 0 < Y i
  /-- Expenditures are positive. -/
  E_pos : ∀ j, 0 < E j
  /-- Producer prices are measurable. -/
  p_meas : Measurable p
  /-- Price indices are measurable. -/
  P_meas : Measurable P
  /-- Incomes are measurable. -/
  Y_meas : Measurable Y
  /-- Expenditures are measurable. -/
  E_meas : Measurable E
  /-- The price index equation at every destination, integrating over origins. -/
  price_index : ∀ j, P j ^ (-ϕ) = ∫ i, K i j * p i ^ (-ϕ) ∂μI
  /-- Demand: the sales from each origin to each destination are given by `sales`. -/
  demand : X = sales K ϕ p P E
  /-- The income equation at every origin, integrating sales over destinations. -/
  income : ∀ i, Y i = ∫ j, X i j ∂μJ

/-- The trade equations with sales `X` replaced by the demand formula, which leaves equations in the
prices `p` and `P` at given incomes and expenditures. `priceEquations_iff` writes them out. -/
def PriceEquations (μI : Measure I) (μJ : Measure J) (K : TradeKernel I J) (ϕ : ℝ)
    (p : I → ℝ) (P : J → ℝ) (Y : I → ℝ) (E : J → ℝ) : Prop :=
  TradeEquations μI μJ K ϕ p P Y E (sales K ϕ p P E)

variable {μI : Measure I} {μJ : Measure J} {K : TradeKernel I J} {ϕ : ℝ}
  {p Y : I → ℝ} {P E : J → ℝ} {X : I → J → ℝ}

/-- A nonzero demand elasticity lets us solve for the price index. -/
theorem TradeEquations.price_index_eq (h : TradeEquations μI μJ K ϕ p P Y E X) (j : J) :
    P j = (∫ i, K i j * p i ^ (-ϕ) ∂μI) ^ (-ϕ)⁻¹ := by
  rw [← h.price_index j, Real.rpow_rpow_inv (h.P_pos j).le (neg_ne_zero.mpr h.elasticity_ne_zero)]

/-- Purchases at each destination are integrable over origins and add up to its expenditure. -/
theorem TradeEquations.integral_sales_eq_expenditure
    (h : TradeEquations μI μJ K ϕ p P Y E X) (j : J) :
    Integrable (fun i => X i j) μI ∧ (∫ i, X i j ∂μI) = E j := by
  have hcol : (∫ i, X i j ∂μI) = E j := by
    have hp := (Real.rpow_pos_of_pos (h.P_pos j) ϕ).ne'
    rw [h.demand]
    unfold sales
    rw [integral_mul_const, integral_mul_const, ← h.price_index, Real.rpow_neg (h.P_pos j).le,
        inv_mul_cancel₀ hp, one_mul]
  exact ⟨Integrable.of_integral_ne_zero (by rw [hcol]; exact (h.E_pos j).ne'), hcol⟩

/-- When both measures are s-finite and expenditure is integrable, income is integrable and world
income equals world expenditure. -/
theorem TradeEquations.total_income_eq_total_expenditure [SFinite μI] [SFinite μJ]
    (h : TradeEquations μI μJ K ϕ p P Y E X) (hE : Integrable E μJ) :
    Integrable Y μI ∧ (∫ i, Y i ∂μI) = ∫ j, E j ∂μJ := by
  have hm : Measurable (Function.uncurry X) := by
    rw [h.demand]
    exact ((K.measurable.mul ((h.p_meas.comp measurable_fst).pow_const (-ϕ))).mul
        ((h.P_meas.comp measurable_snd).pow_const ϕ)).mul (h.E_meas.comp measurable_snd)
  have hnon (i : I) (j : J) : 0 ≤ X i j := by
    rw [h.demand]
    exact mul_nonneg (mul_nonneg (mul_nonneg (K.nonneg i j) (Real.rpow_nonneg (h.p_pos i).le _))
      (Real.rpow_nonneg (h.P_pos j).le _)) (h.E_pos j).le
  have hprod : Integrable (Function.uncurry X) (μI.prod μJ) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨
      Filter.Eventually.of_forall (fun j => (h.integral_sales_eq_expenditure j).1), ?_⟩
    have hnorm : (fun j => ∫ i, ‖Function.uncurry X (i,j)‖ ∂μI) = E := by
      funext j
      simp only [Function.uncurry, Real.norm_eq_abs, abs_of_nonneg (hnon _ _)]
      exact (h.integral_sales_eq_expenditure j).2
    rw [hnorm]
    exact hE
  have hcol : (fun j => ∫ i, X i j ∂μI) = E := funext fun j => (h.integral_sales_eq_expenditure j).2
  rw [funext h.income]
  exact ⟨hprod.integral_prod_left, (integral_integral_swap hprod).trans (by rw [hcol])⟩

private theorem scaled_row (hp : ∀ i, 0 < p i) (i : I) :
    p i ^ ϕ * (∫ j, sales K ϕ p P E i j ∂μJ) = ∫ j, K i j * P j ^ ϕ * E j ∂μJ := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with j
  unfold sales
  rw [Real.rpow_neg (hp i).le]
  have hpow := Real.rpow_pos_of_pos (hp i) ϕ
  field_simp

/-- Eliminating sales leaves the price equations, and demand recovers sales. -/
theorem tradeEquations_iff_priceEquations :
    TradeEquations μI μJ K ϕ p P Y E X ↔
      PriceEquations μI μJ K ϕ p P Y E ∧ X = sales K ϕ p P E := by
  constructor
  · intro h
    have hX := h.demand
    subst hX
    exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩
    exact h

/-- At a nonzero elasticity and positive, measurable prices, incomes, and expenditures, the price
equations are the price index equation and an income equation with the producer price factored
out. -/
theorem priceEquations_iff (hϕ : ϕ ≠ 0) (hp : ∀ i, 0 < p i) (hP : ∀ j, 0 < P j)
    (hY : ∀ i, 0 < Y i) (hE : ∀ j, 0 < E j) (p_meas : Measurable p)
    (P_meas : Measurable P) (Y_meas : Measurable Y) (E_meas : Measurable E) :
    PriceEquations μI μJ K ϕ p P Y E ↔
      (∀ j, P j ^ (-ϕ) = ∫ i, K i j * p i ^ (-ϕ) ∂μI) ∧
      ∀ i, p i ^ ϕ * Y i = ∫ j, K i j * P j ^ ϕ * E j ∂μJ := by
  have hrow (i : I) : Y i = ∫ j, sales K ϕ p P E i j ∂μJ ↔
      p i ^ ϕ * Y i = ∫ j, K i j * P j ^ ϕ * E j ∂μJ := by
    rw [← scaled_row hp i]
    exact (mul_right_inj' (Real.rpow_pos_of_pos (hp i) ϕ).ne').symm
  constructor
  · intro h
    exact ⟨h.price_index, fun i => (hrow i).mp (h.income i)⟩
  · rintro ⟨hb, hi⟩
    exact ⟨hϕ, hp, hP, hY, hE, p_meas, P_meas, Y_meas, E_meas, hb, rfl,
      fun i => (hrow i).mpr (hi i)⟩

/-- Multiplying incomes and expenditures by the same positive factor preserves the price
solutions. -/
theorem priceEquations_smul_income_iff {a : ℝ} (ha : 0 < a) :
    PriceEquations μI μJ K ϕ p P (a • Y) (a • E) ↔
      PriceEquations μI μJ K ϕ p P Y E := by
  have scale {b : ℝ} (hb : 0 < b) {U : I → ℝ} {V : J → ℝ}
      (h : PriceEquations μI μJ K ϕ p P U V) :
      PriceEquations μI μJ K ϕ p P (b • U) (b • V) := by
    refine ⟨h.elasticity_ne_zero, h.p_pos, h.P_pos, fun i => mul_pos hb (h.Y_pos i),
      fun j => mul_pos hb (h.E_pos j), h.p_meas, h.P_meas, measurable_const.mul h.Y_meas,
      measurable_const.mul h.E_meas, h.price_index, rfl, ?_⟩
    intro i
    have hs (j : J) : sales K ϕ p P (b • V) i j = b * sales K ϕ p P V i j := by
      simp only [sales, Pi.smul_apply, smul_eq_mul]; ring
    simp only [hs, integral_const_mul, Pi.smul_apply, smul_eq_mul, h.income i]
  refine ⟨fun h => ?_, scale ha⟩
  simpa only [smul_smul, inv_mul_cancel₀ ha.ne', one_smul] using scale (inv_pos.mpr ha) h

end MathEconLib.Spatial.Gravity
