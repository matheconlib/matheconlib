/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.ComparativeStatics
public import MathEconLib.Pricing.ValueDistribution.UniformPricing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The optimal uniform posted price is monotone in the market

A seller posts a price to a buyer whose value is uniform on `[a, b]`, and keeps a good worth the
continuation value `r` if there is no sale. The feasible prices form the interval `[a, b]`, so the
feasible set moves with the market. This file applies the sufficiency half of Milgrom and Shannon
(1994, Theorem 4) to show that the optimal price `uniformOptimalPrice a b r` is monotone in
`(a, b, r)`.

On feasible prices, `sellerProfit_uniformInterval` gives the profit
`r - c + (p - r) * ((b - p) / (b - a))`, where `c` is the acquisition cost. Since `a < b`, this is
`r - c` plus `(p - r) * (b - p)` divided by `b - a`, so on `[a, b]` the objective
`(p - r) * (b - p)` ranks prices as the seller's profit does. Single crossing compares every pair
of prices, including infeasible ones, and there the seller's profit is not this formula and can
violate single crossing: with `a = r = 0`, the prices `2` and `3` tie when `b = 1`, but `2` is
strictly better when `b = 3`, as an example below checks. So the objective is `(p - r) * (b - p)`
at every price, and value-induced choice compares only feasible prices. The checks of the
theorem's hypotheses are short:

* Prices form a chain, so every seller preference is quasisupermodular.
* For prices `p ≤ p'`, the gain from `p` to `p'` is `(p' - p) * (b + r - p - p')`. It does not
  fall as `b` or `r` rises, so the objective has increasing differences and therefore the single
  crossing property.
* Closed intervals with rising endpoints are strongly ordered.

Theorem 4 then orders the sets of optimal prices. On `[a, b]` the optimal price is the unique
maximizer, so the ordering of the sets is monotonicity of the price.

The comparison uses only the gain and the uniqueness of the maximizer (`ofValue_objective`). It
does not use the closed-form lemmas `monotone_uniformOptimalPrice_lowerEndpoint`,
`monotone_uniformOptimalPrice_upperEndpoint` and `monotone_uniformOptimalPrice_continuationValue`,
which give the same inequality one parameter at a time and without `a < b`; the last example
records this.

## Main statements

* `UniformMarket.sellerProfit_le_sellerProfit_iff`: on feasible prices, the objective ranks prices
  as the seller's profit does.
* `UniformMarket.singleCrossing_objective`: the objective has the single crossing property.
* `UniformMarket.ofValue_objective`: on feasible prices, the optimal price is the unique maximizer.
* `UniformMarket.strongSetLE_ofValue_objective`: Theorem 4 applied to the market; the sets of
  optimal prices rise in the strong set order.
* `UniformMarket.monotone_optimalPrice`: the optimal price is monotone in the market.
* `uniformOptimalPrice_le_uniformOptimalPrice`: the same comparison for explicit parameters.

## References

Paul Milgrom and Chris Shannon (1994), *Monotone Comparative Statics*, *Econometrica* **62**(1),
157–180, Theorem 4. [DOI: 10.2307/2951479](https://doi.org/10.2307/2951479).
-/

@[expose] public section

noncomputable section

namespace MathEconLibExamples.ComparativeStatics.UniformPricing

open MathEconLib MathEconLib.ComparativeStatics MathEconLib.Choice MathEconLib.Preferences
open MathEconLib.ValueDistribution Set

/-- A uniform posted-price market: the buyer's value is uniform on `[a, b]` with `a < b`, and the
seller's continuation value is `r`. -/
structure UniformMarket where
  /-- The lowest buyer value. -/
  a : ℝ
  /-- The highest buyer value. -/
  b : ℝ
  /-- The seller's continuation value. -/
  r : ℝ
  /-- The value interval is nondegenerate. -/
  a_lt_b : a < b

namespace UniformMarket

/-- Markets are ordered coordinatewise. -/
instance : PartialOrder UniformMarket :=
  PartialOrder.lift (fun m ↦ (m.a, m.b, m.r)) fun m m' h ↦ by
    cases m
    cases m'
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl

theorem le_def {m m' : UniformMarket} : m ≤ m' ↔ m.a ≤ m'.a ∧ m.b ≤ m'.b ∧ m.r ≤ m'.r :=
  Iff.rfl

/-- The objective `(price - r) * (b - price)`, used at every price. On feasible prices it ranks
prices as the seller's profit does (`sellerProfit_le_sellerProfit_iff`). -/
def objective (m : UniformMarket) (price : ℝ) : ℝ :=
  (price - m.r) * (m.b - price)

/-- On feasible prices, the seller's profit is `r - c` plus the objective divided by `b - a`, where
`c` is the acquisition cost. -/
theorem sellerProfit_eq_objective (c : ℝ) (m : UniformMarket) {price : ℝ}
    (hprice : price ∈ Icc m.a m.b) :
    (uniformInterval m.a m.b m.a_lt_b).sellerProfit
        (SingleParameterProblem.postedPriceProblem m.a m.b price) m.r c =
      m.r - c + objective m price / (m.b - m.a) := by
  rw [sellerProfit_uniformInterval m.a m.b m.a_lt_b price m.r c hprice, objective, mul_div_assoc]

/-- On feasible prices, the objective ranks prices as the seller's profit does. -/
theorem sellerProfit_le_sellerProfit_iff (c : ℝ) (m : UniformMarket) {p q : ℝ}
    (hp : p ∈ Icc m.a m.b) (hq : q ∈ Icc m.a m.b) :
    (uniformInterval m.a m.b m.a_lt_b).sellerProfit
          (SingleParameterProblem.postedPriceProblem m.a m.b p) m.r c ≤
        (uniformInterval m.a m.b m.a_lt_b).sellerProfit
          (SingleParameterProblem.postedPriceProblem m.a m.b q) m.r c ↔
      objective m p ≤ objective m q := by
  rw [sellerProfit_eq_objective c m hp, sellerProfit_eq_objective c m hq, add_le_add_iff_left,
    div_le_div_iff_of_pos_right (sub_pos.mpr m.a_lt_b)]

/-- The gain from raising the price from `p` to `p'`. -/
theorem objective_sub_objective (m : UniformMarket) (p p' : ℝ) :
    objective m p' - objective m p = (p' - p) * (m.b + m.r - p - p') := by
  unfold objective
  ring

/-- The objective has the single crossing property in `(price; market)`. For prices `p ≤ p'`, the
gain `(p' - p) * (b + r - p - p')` from `p` to `p'` does not fall as the market rises. -/
theorem singleCrossing_objective :
    SingleCrossing fun m : UniformMarket ↦ Preference.ofUtility (objective m) := by
  have hrise {p p' : ℝ} {m m' : UniformMarket} (hp : p ≤ p') (hm : m ≤ m') :
      objective m p' - objective m p ≤ objective m' p' - objective m' p := by
    obtain ⟨-, hb, hr⟩ := le_def.mp hm
    rw [objective_sub_objective, objective_sub_objective]
    exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hp)
  refine (singleCrossing_ofUtility_iff (f := fun price m ↦ objective m price)).mpr ⟨?_, ?_⟩
  · intro p p' m m' hp hm h
    linarith [hrise hp hm]
  · intro p p' m m' hp hm h
    linarith [hrise hp hm]

/-- On feasible prices, the projected peak `uniformOptimalPrice a b r` is the unique maximizer of
the objective. Existence and uniqueness come from `isMaxOn_sellerProfit_uniformInterval` and
`uniformOptimalPrice_eq_of_isMaxOn_sellerProfit_uniformInterval`. -/
theorem ofValue_objective (m : UniformMarket) :
    ChoiceFunction.ofValue (objective m) (Icc m.a m.b) = {uniformOptimalPrice m.a m.b m.r} := by
  -- At a feasible candidate, maximizing the objective is maximizing the seller's profit.
  have hiff {price : ℝ} (hprice : price ∈ Icc m.a m.b) :
      IsMaxOn (objective m) (Icc m.a m.b) price ↔
        IsMaxOn (fun q ↦ (uniformInterval m.a m.b m.a_lt_b).sellerProfit
          (SingleParameterProblem.postedPriceProblem m.a m.b q) m.r 0) (Icc m.a m.b) price := by
    simp only [isMaxOn_iff]
    exact forall₂_congr fun q hq ↦ (sellerProfit_le_sellerProfit_iff 0 m hq hprice).symm
  ext price
  rw [ChoiceFunction.mem_ofValue, mem_singleton_iff]
  constructor
  · rintro ⟨hprice, hmax⟩
    exact uniformOptimalPrice_eq_of_isMaxOn_sellerProfit_uniformInterval m.a m.b m.a_lt_b
      price m.r 0 hprice ((hiff hprice).mp hmax)
  · rintro rfl
    have hmem := uniformOptimalPrice_mem_Icc m.a m.b m.r m.a_lt_b
    exact ⟨hmem, (hiff hmem).mpr (isMaxOn_sellerProfit_uniformInterval m.a m.b m.a_lt_b m.r 0)⟩

/-- **Milgrom and Shannon (1994), Theorem 4 (sufficiency), applied to uniform pricing.** As the
market rises, the set of optimal feasible prices rises in the strong set order, although the
feasible interval `[a, b]` moves with the market. -/
theorem strongSetLE_ofValue_objective {m m' : UniformMarket} (hm : m ≤ m') :
    StrongSetLE (ChoiceFunction.ofValue (objective m) (Icc m.a m.b))
      (ChoiceFunction.ofValue (objective m') (Icc m'.a m'.b)) :=
  strongSetLE_ofValue (f := fun price m ↦ objective m price)
    (fun _ ↦ quasisupermodular_of_linearOrder _) singleCrossing_objective hm
    (strongSetLE_Icc (le_def.mp hm).1 (le_def.mp hm).2.1)

/-- The optimal uniform posted price is monotone in the market: raising the lowest value, the
highest value or the seller's continuation value cannot lower it. -/
theorem monotone_optimalPrice :
    Monotone fun m : UniformMarket ↦ uniformOptimalPrice m.a m.b m.r := fun m m' hm ↦ by
  simpa only [ofValue_objective, strongSetLE_singleton_iff] using strongSetLE_ofValue_objective hm

end UniformMarket

/-- Raising the lowest value, the highest value and the continuation value together cannot lower
the optimal uniform posted price. The hypotheses `a < b` and `a' < b'` belong to the uniform
model; the closed-form route in the last example does not need them. -/
theorem uniformOptimalPrice_le_uniformOptimalPrice {a b r a' b' r' : ℝ} (hab : a < b)
    (hab' : a' < b') (ha : a ≤ a') (hb : b ≤ b') (hr : r ≤ r') :
    uniformOptimalPrice a b r ≤ uniformOptimalPrice a' b' r' :=
  UniformMarket.monotone_optimalPrice
    (show (⟨a, b, r, hab⟩ : UniformMarket) ≤ ⟨a', b', r', hab'⟩ from
      UniformMarket.le_def.mpr ⟨ha, hb, hr⟩)

/-- At infeasible prices the seller's profit is not the closed form, and it can violate single
crossing. With `a = r = 0` and no acquisition cost, the prices `2` and `3` tie when `b = 1`,
because the probability of purchase is zero at both, but `2` is strictly better when `b = 3`. -/
example :
    (uniformInterval 0 1 one_pos).sellerProfit
        (SingleParameterProblem.postedPriceProblem 0 1 2) 0 0 =
      (uniformInterval 0 1 one_pos).sellerProfit
        (SingleParameterProblem.postedPriceProblem 0 1 3) 0 0 ∧
    (uniformInterval 0 3 three_pos).sellerProfit
        (SingleParameterProblem.postedPriceProblem 0 3 3) 0 0 <
      (uniformInterval 0 3 three_pos).sellerProfit
        (SingleParameterProblem.postedPriceProblem 0 3 2) 0 0 := by
  -- The probability of purchase is zero at or above the upper endpoint.
  have hzero {price : ℝ} (hprice : 1 ≤ price) :
      (uniformInterval 0 1 one_pos).probAtLeast price = 0 := by
    have htop := uniformInterval_probAtLeast 0 1 one_pos 1 ⟨zero_le_one, le_rfl⟩
    norm_num at htop
    exact le_antisymm ((antitone_probAtLeast _ hprice).trans_eq htop) (probAtLeast_nonneg _ _)
  simp only [sellerProfit_postedPriceProblem]
  rw [hzero (price := 2) (by norm_num), hzero (price := 3) (by norm_num),
    uniformInterval_probAtLeast 0 3 three_pos 3 ⟨by norm_num, le_rfl⟩,
    uniformInterval_probAtLeast 0 3 three_pos 2 ⟨by norm_num, by norm_num⟩]
  norm_num

/-- The closed-form lemmas give the same comparison one parameter at a time. -/
example {a b r a' b' r' : ℝ} (ha : a ≤ a') (hb : b ≤ b') (hr : r ≤ r') :
    uniformOptimalPrice a b r ≤ uniformOptimalPrice a' b' r' :=
  (monotone_uniformOptimalPrice_lowerEndpoint b r ha).trans <|
    (monotone_uniformOptimalPrice_upperEndpoint a' r hb).trans
      (monotone_uniformOptimalPrice_continuationValue a' b' hr)

end MathEconLibExamples.ComparativeStatics.UniformPricing
