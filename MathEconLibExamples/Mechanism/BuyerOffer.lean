/-
Copyright (c) 2026 Saurav Bellam, Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Saurav Bellam, Bradford Cowgill
-/
module

public import MathEconLib.Mechanism.BilateralTrade.TwoCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Buyer's offers against a two-cost seller: what a reserve does, and how much it guarantees

Two checked instances of buyer-offering from a price menu.

## What a reserve does

The seller's cost is `0` or `1`, each with probability `1 / 2` (Bellam 2026, Section 1.2).

* Without a reserve, a buyer with value `3 / 2` names the price `0`. Only the seller with cost `0`
  accepts, and the gains are `3 / 4` against a first best of `1`
  (`isBestResponse_univ_three_halves_iff`, `gains_three_halves_zero`,
  `firstBestGains_three_halves`).
* Under the reserve `3 / 5` she names the price `1`, and the outcome is efficient
  (`isBestResponse_reserve_three_halves_iff`, `gains_three_halves_one`).
* The same reserve shuts out a buyer with value `1 / 2`, who would have traded with the seller of
  cost `0` (`isBestResponse_univ_one_half_iff`, `isBestResponse_reserve_one_half_iff`,
  `firstBestGains_one_half`).

In each case the best response is unique. The price `0` is accepted by the seller whose cost is
exactly `0`: the seller accepts at a tie.

## How much a reserve guarantees

The seller's cost is `0` with probability `1 / 1000` and `1` otherwise. The buyer's value is
`1 / 1000` with probability `999 / 1000` and `1000999 / 1000000` otherwise (Bellam 2026, ancillary
file `Brproofs/Tight2.lean`).

* `two_thirds_le_max_gains` applies `BuyerOffer.two_thirds_mul_firstBestGains_le_max`: whatever
  best responses the two buyer values choose, the better of the reserves `0` and `1` obtains at
  least two thirds of the first-best gains, which are `1499 / 500000000`. Best responses are
  required at the two values in the support of the buyer's law only.
* `isBestResponse_reserve_zero_low`, `isBestResponse_reserve_zero_high`,
  `isBestResponse_reserve_one_low` and `isBestResponse_reserve_one_high` exhibit best responses,
  so the hypotheses can be met. With these, the reserve `0` obtains about `0.6671` of the first
  best and the reserve `1` about `0.6668` (`integral_gains_reserve_zero`,
  `integral_gains_reserve_one`).
* `gains_le_of_isBestResponse_menu` bounds expected gains by `0.668` of the first best on this
  instance for any common price menu with best responses at both values. If the menu contains
  a price in `[0, 1 / 1000]`, the high buyer misses the high-cost seller. Otherwise the low
  buyer never trades. `gains_le_of_isBestResponse` specializes this bound to reserves.

## References

Saurav Bellam (2026), *Improved Welfare Bounds for Buyer-Offering with a Reserve in Bilateral
Trade*, Section 1.2, Theorem 1 and Appendix G, Definition 4.
[arXiv:2612.03036](https://arxiv.org/abs/2612.03036).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open MathEconLib.BilateralTrade MathEconLib.BilateralTrade.BuyerOffer
open scoped ENNReal NNReal

namespace MathEconLib.Examples.Mechanism.BuyerOffer

/-! ### Laws on two points -/

/-- The law with mass `w` at `a` and mass `1 - w` at `b`. -/
def twoPoint (w : ℝ≥0) (hw : w ≤ 1) (a b : ℝ) : ValueDistribution :=
  ⟨(w : ℝ≥0∞) • Measure.dirac a + ((1 - w : ℝ≥0) : ℝ≥0∞) • Measure.dirac b, ⟨by
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one, ← ENNReal.coe_add, add_tsub_cancel_of_le hw, ENNReal.coe_one]⟩⟩

section twoPoint

variable {w : ℝ≥0} {hw : w ≤ 1} {a b : ℝ}

theorem coe_twoPoint :
    (twoPoint w hw a b : Measure ℝ) =
      (w : ℝ≥0∞) • Measure.dirac a + ((1 - w : ℝ≥0) : ℝ≥0∞) • Measure.dirac b :=
  rfl

/-- A property that holds at both points holds almost surely. -/
theorem ae_twoPoint {P : ℝ → Prop} (ha : P a) (hb : P b) :
    ∀ᵐ x ∂(twoPoint w hw a b : Measure ℝ), P x := by
  rw [coe_twoPoint, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure (by simpa [ae_dirac_eq] using ha) _,
    Measure.ae_smul_measure (by simpa [ae_dirac_eq] using hb) _⟩

/-- Every function is integrable against a law on two points. -/
theorem integrable_twoPoint (g : ℝ → ℝ) : Integrable g (twoPoint w hw a b : Measure ℝ) :=
  ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp))

/-- Expectations against a law on two points. -/
theorem integral_twoPoint (g : ℝ → ℝ) :
    ∫ x, g x ∂(twoPoint w hw a b : Measure ℝ) = w * g a + (1 - w) * g b := by
  rw [coe_twoPoint, integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp)), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.coe_toReal,
    ENNReal.coe_toReal, NNReal.coe_sub hw, NNReal.coe_one, smul_eq_mul, smul_eq_mul]

theorem real_singleton_left (hab : a ≠ b) : (twoPoint w hw a b : Measure ℝ).real {a} = w := by
  rw [← integral_indicator_one (measurableSet_singleton a), integral_twoPoint]
  simp [hab.symm]

theorem real_singleton_right (hab : a ≠ b) :
    (twoPoint w hw a b : Measure ℝ).real {b} = 1 - w := by
  rw [← integral_indicator_one (measurableSet_singleton b), integral_twoPoint]
  simp [hab]

end twoPoint

/-! ### What a reserve does -/

/-- The seller's cost is `0` or `1`, each with probability `1 / 2`. -/
def coinCost : ValueDistribution := twoPoint (1 / 2) (by norm_num) 0 1

theorem ae_coinCost : ∀ᵐ c ∂(coinCost : Measure ℝ), c = 0 ∨ c = 1 :=
  ae_twoPoint (Or.inl rfl) (Or.inr rfl)

/-- The price `p` is accepted with probability `1 / 2` from `0` on and `1` from `1` on. -/
theorem profit_coinCost (v p : ℝ) :
    profit coinCost v (some p) =
      (v - p) * ((if 0 ≤ p then 1 / 2 else 0) + if 1 ≤ p then 1 / 2 else 0) := by
  rw [profit_some, cdf_of_ae_eq_or_eq zero_ne_one ae_coinCost, coinCost,
    real_singleton_left zero_ne_one, real_singleton_right zero_ne_one]
  norm_num

theorem gains_coinCost (v p : ℝ) :
    gains coinCost v (some p) =
      (if 0 ≤ p then 1 / 2 * v else 0) + if 1 ≤ p then 1 / 2 * (v - 1) else 0 := by
  rw [gains_some_of_ae_eq_or_eq zero_ne_one ae_coinCost, coinCost,
    real_singleton_left zero_ne_one, real_singleton_right zero_ne_one]
  norm_num

theorem firstBestGains_coinCost (v : ℝ) :
    firstBestGains coinCost v = 1 / 2 * max v 0 + 1 / 2 * max (v - 1) 0 := by
  rw [firstBestGains_of_ae_eq_or_eq zero_ne_one ae_coinCost, coinCost,
    real_singleton_left zero_ne_one, real_singleton_right zero_ne_one]
  norm_num

/-- Naming the price `0` earns the buyer with value `3 / 2` a profit of `3 / 4`. -/
theorem profit_three_halves_zero : profit coinCost (3 / 2) (some 0) = 3 / 4 := by
  rw [profit_coinCost]
  norm_num

/-- Naming the price `1` earns the buyer with value `3 / 2` a profit of `1 / 2`. -/
theorem profit_three_halves_one : profit coinCost (3 / 2) (some 1) = 1 / 2 := by
  rw [profit_coinCost]
  norm_num

/-- Naming the price `0` earns the buyer with value `1 / 2` a profit of `1 / 4`. -/
theorem profit_one_half_zero : profit coinCost (1 / 2) (some 0) = 1 / 4 := by
  rw [profit_coinCost]
  norm_num

/-- Without a reserve, the buyer with value `3 / 2` names the price `0`: a profit of `3 / 4` from
the seller with cost `0` is better than a profit of `1 / 2` from both sellers. -/
theorem isBestResponse_univ_three_halves_iff {o : Offer} :
    IsBestResponse coinCost univ (3 / 2) o ↔ o = some 0 := by
  constructor
  · intro h
    have h₀ := h.profit_le (Offer.some_mem_allowed.2 (mem_univ (0 : ℝ)))
    rw [profit_three_halves_zero] at h₀
    cases o with
    | none => norm_num at h₀
    | some p =>
      rw [profit_coinCost] at h₀
      congr 1
      split_ifs at h₀ <;> linarith
  · rintro rfl
    refine isBestResponse_iff.2 ⟨Offer.some_mem_allowed.2 (mem_univ _), fun o' _ ↦ ?_⟩
    rw [profit_three_halves_zero]
    cases o' with
    | none => norm_num
    | some p =>
      rw [profit_coinCost]
      split_ifs <;> linarith

/-- The price `0` trades with the seller of cost `0` only. -/
theorem gains_three_halves_zero : gains coinCost (3 / 2) (some 0) = 3 / 4 := by
  rw [gains_coinCost]
  norm_num

/-- The first best trades with both sellers. -/
theorem firstBestGains_three_halves : firstBestGains coinCost (3 / 2) = 1 := by
  rw [firstBestGains_coinCost]
  norm_num

/-- Under the reserve `3 / 5`, the buyer with value `3 / 2` names the price `1`: her cheapest
offer now earns `9 / 20`, less than the `1 / 2` from trading with both sellers. -/
theorem isBestResponse_reserve_three_halves_iff {o : Offer} :
    IsBestResponse coinCost (Ici (3 / 5)) (3 / 2) o ↔ o = some 1 := by
  have h1 : (1 : ℝ) ∈ Ici (3 / 5 : ℝ) := mem_Ici.2 (by norm_num)
  constructor
  · intro h
    have h₁ := h.profit_le (Offer.some_mem_allowed.2 h1)
    rw [profit_three_halves_one] at h₁
    cases o with
    | none => norm_num at h₁
    | some p =>
      have hp : (3 / 5 : ℝ) ≤ p := Offer.some_mem_allowed.1 h.mem_allowed
      rw [profit_coinCost] at h₁
      congr 1
      split_ifs at h₁ <;> linarith
  · rintro rfl
    refine isBestResponse_iff.2 ⟨Offer.some_mem_allowed.2 h1, fun o' ho' ↦ ?_⟩
    rw [profit_three_halves_one]
    cases o' with
    | none => norm_num
    | some p =>
      have hp : (3 / 5 : ℝ) ≤ p := Offer.some_mem_allowed.1 ho'
      rw [profit_coinCost]
      split_ifs <;> linarith

/-- The price `1` trades with both sellers, so the reserve `3 / 5` makes the outcome efficient
for the buyer with value `3 / 2`. -/
theorem gains_three_halves_one :
    gains coinCost (3 / 2) (some 1) = firstBestGains coinCost (3 / 2) := by
  rw [gains_coinCost, firstBestGains_coinCost]
  norm_num

/-- Without a reserve, the buyer with value `1 / 2` names the price `0` and trades with the
seller of cost `0`. -/
theorem isBestResponse_univ_one_half_iff {o : Offer} :
    IsBestResponse coinCost univ (1 / 2) o ↔ o = some 0 := by
  constructor
  · intro h
    have h₀ := h.profit_le (Offer.some_mem_allowed.2 (mem_univ (0 : ℝ)))
    rw [profit_one_half_zero] at h₀
    cases o with
    | none => norm_num at h₀
    | some p =>
      rw [profit_coinCost] at h₀
      congr 1
      split_ifs at h₀ <;> linarith
  · rintro rfl
    refine isBestResponse_iff.2 ⟨Offer.some_mem_allowed.2 (mem_univ _), fun o' _ ↦ ?_⟩
    rw [profit_one_half_zero]
    cases o' with
    | none => norm_num
    | some p =>
      rw [profit_coinCost]
      split_ifs <;> linarith

/-- Under the reserve `3 / 5`, the buyer with value `1 / 2` stays out: every allowed price exceeds
her value and is accepted with positive probability. -/
theorem isBestResponse_reserve_one_half_iff {o : Offer} :
    IsBestResponse coinCost (Ici (3 / 5)) (1 / 2) o ↔ o = none := by
  constructor
  · intro h
    have h₀ := h.profit_nonneg
    cases o with
    | none => rfl
    | some p =>
      have hp : (3 / 5 : ℝ) ≤ p := Offer.some_mem_allowed.1 h.mem_allowed
      rw [profit_coinCost] at h₀
      split_ifs at h₀ <;> linarith
  · rintro rfl
    refine isBestResponse_iff.2 ⟨Offer.none_mem_allowed _, fun o' ho' ↦ ?_⟩
    cases o' with
    | none => exact le_rfl
    | some p =>
      have hp : (3 / 5 : ℝ) ≤ p := Offer.some_mem_allowed.1 ho'
      rw [profit_coinCost, profit_none]
      split_ifs <;> linarith

/-- The reserve `3 / 5` loses the trade between the buyer with value `1 / 2` and the seller with
cost `0`, which is worth `1 / 4` in expectation. -/
theorem firstBestGains_one_half : firstBestGains coinCost (1 / 2) = 1 / 4 := by
  rw [firstBestGains_coinCost]
  norm_num

/-! ### How much a reserve guarantees -/

/-- The seller's cost is `0` with probability `1 / 1000` and `1` otherwise. -/
def tightCost : ValueDistribution := twoPoint (1 / 1000) (by simp) 0 1

/-- The low value of the buyer. A reserve above it shuts this buyer out. -/
def lowValue : ℝ := 1 / 1000

/-- The high buyer prefers every price in `[0, lowValue]` to the price `1`. -/
def highValue : ℝ := 1000999 / 1000000

/-- The buyer's value is `lowValue` with probability `999 / 1000` and `highValue` otherwise. -/
def tightValue : ValueDistribution :=
  twoPoint (999 / 1000) (by rw [div_le_one (by norm_num)]; norm_num) lowValue highValue

theorem ae_tightCost : ∀ᵐ c ∂(tightCost : Measure ℝ), c = 0 ∨ c = 1 :=
  ae_twoPoint (Or.inl rfl) (Or.inr rfl)

theorem profit_tightCost (v p : ℝ) :
    profit tightCost v (some p) =
      (v - p) * ((if 0 ≤ p then 1 / 1000 else 0) + if 1 ≤ p then 999 / 1000 else 0) := by
  rw [profit_some, cdf_of_ae_eq_or_eq zero_ne_one ae_tightCost, tightCost,
    real_singleton_left zero_ne_one, real_singleton_right zero_ne_one]
  norm_num

theorem gains_tightCost (v p : ℝ) :
    gains tightCost v (some p) =
      (if 0 ≤ p then 1 / 1000 * v else 0) + if 1 ≤ p then 999 / 1000 * (v - 1) else 0 := by
  rw [gains_some_of_ae_eq_or_eq zero_ne_one ae_tightCost, tightCost,
    real_singleton_left zero_ne_one, real_singleton_right zero_ne_one]
  norm_num

theorem firstBestGains_tightCost (v : ℝ) :
    firstBestGains tightCost v = 1 / 1000 * max v 0 + 999 / 1000 * max (v - 1) 0 := by
  rw [firstBestGains_of_ae_eq_or_eq zero_ne_one ae_tightCost, tightCost,
    real_singleton_left zero_ne_one, real_singleton_right zero_ne_one]
  norm_num

/-- Expectations over the buyer's value. -/
theorem integral_tightValue (g : ℝ → ℝ) :
    ∫ v, g v ∂(tightValue : Measure ℝ) = 999 / 1000 * g lowValue + 1 / 1000 * g highValue := by
  rw [tightValue, integral_twoPoint]
  norm_num

/-- The first-best expected gains from trade of the instance. -/
theorem integral_firstBestGains :
    ∫ v, firstBestGains tightCost v ∂(tightValue : Measure ℝ) = 1499 / 500000000 := by
  rw [integral_tightValue, firstBestGains_tightCost, firstBestGains_tightCost, lowValue, highValue]
  norm_num

/-- **Checked application of the two-thirds bound.** Let `σL` select best responses under the
reserve `0` and `σH` under the reserve `1`, at the two values of the buyer. Then the better of the
two reserves obtains at least two thirds of the first-best gains from trade. -/
theorem two_thirds_le_max_gains {σL σH : ℝ → Offer}
    (hLlow : IsBestResponse tightCost (Ici 0) lowValue (σL lowValue))
    (hLhigh : IsBestResponse tightCost (Ici 0) highValue (σL highValue))
    (hHlow : IsBestResponse tightCost (Ici 1) lowValue (σH lowValue))
    (hHhigh : IsBestResponse tightCost (Ici 1) highValue (σH highValue)) :
    2 / 3 * (1499 / 500000000 : ℝ) ≤
      max (∫ v, gains tightCost v (σL v) ∂(tightValue : Measure ℝ))
        (∫ v, gains tightCost v (σH v) ∂(tightValue : Measure ℝ)) := by
  rw [← integral_firstBestGains]
  exact two_thirds_mul_firstBestGains_le_max tightValue zero_lt_one ae_tightCost
    (ae_twoPoint hLlow hLhigh) (ae_twoPoint hHlow hHhigh)
    (integrable_twoPoint _) (integrable_twoPoint _) (integrable_twoPoint _)

/-- Under the reserve `0`, the low buyer names the price `0`. -/
theorem isBestResponse_reserve_zero_low : IsBestResponse tightCost (Ici 0) lowValue (some 0) := by
  refine isBestResponse_iff.2 ⟨Offer.some_mem_allowed.2 self_mem_Ici, fun o' ho' ↦ ?_⟩
  have hπ : profit tightCost lowValue (some 0) = 1 / 1000000 := by
    rw [profit_tightCost, lowValue]
    norm_num
  rw [hπ]
  cases o' with
  | none => norm_num
  | some p =>
    have hp : (0 : ℝ) ≤ p := Offer.some_mem_allowed.1 ho'
    rw [profit_tightCost, lowValue]
    split_ifs <;> linarith

/-- Under the reserve `0`, the high buyer also names the price `0` and misses the seller with
cost `1`. -/
theorem isBestResponse_reserve_zero_high : IsBestResponse tightCost (Ici 0) highValue (some 0) := by
  refine isBestResponse_iff.2 ⟨Offer.some_mem_allowed.2 self_mem_Ici, fun o' ho' ↦ ?_⟩
  have hπ : profit tightCost highValue (some 0) = 1000999 / 1000000000 := by
    rw [profit_tightCost, highValue]
    norm_num
  rw [hπ]
  cases o' with
  | none => norm_num
  | some p =>
    have hp : (0 : ℝ) ≤ p := Offer.some_mem_allowed.1 ho'
    rw [profit_tightCost, highValue]
    split_ifs <;> linarith

/-- Under the reserve `1`, the low buyer stays out. -/
theorem isBestResponse_reserve_one_low : IsBestResponse tightCost (Ici 1) lowValue none := by
  refine isBestResponse_iff.2 ⟨Offer.none_mem_allowed _, fun o' ho' ↦ ?_⟩
  cases o' with
  | none => exact le_rfl
  | some p =>
    have hp : (1 : ℝ) ≤ p := Offer.some_mem_allowed.1 ho'
    rw [profit_tightCost, profit_none, lowValue]
    split_ifs <;> linarith

/-- Under the reserve `1`, the high buyer names the price `1` and trades with both sellers. -/
theorem isBestResponse_reserve_one_high : IsBestResponse tightCost (Ici 1) highValue (some 1) := by
  refine isBestResponse_iff.2 ⟨Offer.some_mem_allowed.2 self_mem_Ici, fun o' ho' ↦ ?_⟩
  have hπ : profit tightCost highValue (some 1) = 999 / 1000000 := by
    rw [profit_tightCost, highValue]
    norm_num
  rw [hπ]
  cases o' with
  | none => norm_num
  | some p =>
    have hp : (1 : ℝ) ≤ p := Offer.some_mem_allowed.1 ho'
    rw [profit_tightCost, highValue]
    split_ifs <;> linarith

/-- Under the reserve `0`, both buyers name the price `0`, and the expected gains are about
`0.6671` of the first best. -/
theorem integral_gains_reserve_zero :
    ∫ v, gains tightCost v (some 0) ∂(tightValue : Measure ℝ) = 1999999 / 1000000000000 := by
  rw [integral_tightValue, gains_tightCost, gains_tightCost, lowValue, highValue]
  norm_num

/-- Under the reserve `1`, only the high buyer trades, and the expected gains are about `0.6668`
of the first best. -/
theorem integral_gains_reserve_one :
    ∫ v, gains tightCost v (if v = highValue then some 1 else none) ∂(tightValue : Measure ℝ) =
      1999 / 1000000000 := by
  rw [integral_tightValue, ite_eq_right (by norm_num [lowValue, highValue]), ite_eq_left rfl,
    gains_none, gains_tightCost, highValue]
  norm_num

/-- No offer creates more gains than the first best. -/
theorem gains_tightCost_le_firstBestGains {v : ℝ} (hv : 0 ≤ v) (o : Offer) :
    gains tightCost v o ≤ firstBestGains tightCost v := by
  rw [firstBestGains_tightCost, max_eq_left hv]
  have hmax := le_max_left (v - 1) 0
  have hmax' := le_max_right (v - 1) 0
  cases o with
  | none => rw [gains_none]; linarith
  | some p =>
    rw [gains_tightCost]
    split_ifs <;> linarith

/-- For any common price menu, every selection of best responses at both values achieves
at most `0.668` of first-best expected gains on this instance. -/
theorem gains_le_of_isBestResponse_menu (menu : Set ℝ) {σ : ℝ → Offer}
    (hlow : IsBestResponse tightCost menu lowValue (σ lowValue))
    (hhigh : IsBestResponse tightCost menu highValue (σ highValue)) :
    ∫ v, gains tightCost v (σ v) ∂(tightValue : Measure ℝ) ≤
      668 / 1000 * ∫ v, firstBestGains tightCost v ∂(tightValue : Measure ℝ) := by
  rw [integral_firstBestGains, integral_tightValue]
  generalize σ lowValue = oL at hlow ⊢
  generalize σ highValue = oH at hhigh ⊢
  have hLfb := gains_tightCost_le_firstBestGains (v := lowValue) (by norm_num [lowValue]) oL
  have hHfb := gains_tightCost_le_firstBestGains (v := highValue) (by norm_num [highValue]) oH
  rw [firstBestGains_tightCost] at hLfb hHfb
  rw [lowValue] at hlow hLfb ⊢
  rw [highValue] at hhigh hHfb ⊢
  norm_num at hLfb hHfb
  by_cases hm : ∃ p ∈ menu, p ∈ Icc (0 : ℝ) (1 / 1000)
  · -- Even the high buyer prefers this affordable offer to trading with both costs.
    obtain ⟨p, hp, hp₀, hp₁⟩ := hm
    have hcmp := hhigh.profit_some_le hp
    rw [← profit_some, profit_tightCost, ite_eq_left hp₀,
      ite_eq_right (not_le.2 (by linarith)), add_zero] at hcmp
    cases oH with
    | none => rw [gains_none]; linarith
    | some q =>
      rw [profit_tightCost] at hcmp
      rw [gains_tightCost]
      split_ifs at hcmp ⊢ <;> linarith
  · -- Without such an offer, the low buyer can only stay out or trade with probability zero.
    cases oL with
    | none => rw [gains_none]; linarith
    | some p =>
      have hπ := hlow.profit_nonneg
      have hp := Offer.some_mem_allowed.1 hlow.mem_allowed
      have hbad : ¬ (0 ≤ p ∧ p ≤ 1 / 1000) := fun h ↦ hm ⟨p, hp, h⟩
      rw [profit_tightCost] at hπ
      rw [gains_tightCost]
      rcases not_and_or.mp hbad with h | h <;> split_ifs at hπ ⊢ <;> linarith

/-- **The two-thirds bound is nearly sharp on this instance.** Every reserve, with every selection
of best responses at the two values of the buyer, obtains at most `0.668` of the first-best gains
from trade. -/
theorem gains_le_of_isBestResponse (r : ℝ) {σ : ℝ → Offer}
    (hlow : IsBestResponse tightCost (Ici r) lowValue (σ lowValue))
    (hhigh : IsBestResponse tightCost (Ici r) highValue (σ highValue)) :
    ∫ v, gains tightCost v (σ v) ∂(tightValue : Measure ℝ) ≤
      668 / 1000 * ∫ v, firstBestGains tightCost v ∂(tightValue : Measure ℝ) :=
  gains_le_of_isBestResponse_menu (Ici r) hlow hhigh

end MathEconLib.Examples.Mechanism.BuyerOffer
