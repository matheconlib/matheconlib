/-
Copyright (c) 2026 Saurav Bellam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Saurav Bellam
-/
module

public import MathEconLib.Mechanism.BilateralTrade.TwoCost
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-cost sellers: the constant two thirds cannot be improved

`BuyerOffer.two_thirds_mul_firstBestGains_le_max` shows that against a two-cost seller the better
of the two reserves obtains at least two thirds of the first-best expected gains from trade. This
file shows that no larger constant works (Bellam 2026, Theorem 1, the upper bound).

For `0 < ε ≤ 1 / 2`, let the cost be `0` with probability `ε` and `1` otherwise, and let the
buyer's value be `ε` with probability `1 - ε` and `1 + ε - ε ^ 2` with probability `ε`. Three
trades have positive gains: the low buyer with the low cost, the high buyer with the low cost, and
the high buyer with the high cost. The first and the third need different prices. If the menu
meets `[0, ε]`, the high buyer prefers an available price below `1` to every price at least `1`, so
the trade with the high cost is lost. If the menu misses `[0, ε]`, no best response of the low buyer
induces trade. Either way the gains are at most `ε ^ 2 * (2 - ε ^ 2)`, against a first best of
`ε ^ 2 * (3 - 2 * ε)`. The ratio tends to `2 / 3` as `ε` tends to `0`.

## Main statements

* `BuyerOffer.exists_forall_menu_integral_gains_le`: for every `ρ > 2 / 3` the same pair of laws
  works for every common buyer price menu and every almost-sure selection of best responses.
* `BuyerOffer.exists_forall_reserve_integral_gains_le`: for every `ρ > 2 / 3` there are a two-cost
  seller and a buyer law with positive first best such that every reserve, with every selection of
  offers that is a best response for almost every value, obtains at most `ρ` times the first best.
* `BuyerOffer.exists_max_integral_gains_lt`: for every `ρ > 2 / 3` there is an instance that meets
  every hypothesis of `two_thirds_mul_firstBestGains_le_max`, with best responses exhibited under
  both reserves, on which the better reserve obtains strictly less than `ρ` times the first best.
  So the constant `2 / 3` in that theorem cannot be replaced by a larger one.

## Scope

The common-menu statement covers buyer-offering for one menu shared by all buyer types.
Bellam (2026), Theorem 17(b), bounds gains for both buyer-offering and seller-offering.
The bounds quantify over best responses supplied almost surely under the buyer's law. The endpoint
statement exhibits best responses under the two reserves `0` and `1` of the lower bound.

The worked example in `MathEconLibExamples/Mechanism/BuyerOffer.lean` applies
`BuyerOffer.integral_gains_le_of_bernoulli_laws` at `ε = 1 / 1000`.

## References

Saurav Bellam (2026), *Improved Welfare Bounds for Buyer-Offering with a Reserve in Bilateral
Trade*, Theorem 1 (Section 3.1) and Theorem 17(b) (Appendix G).
[arXiv:2612.03036v2](https://arxiv.org/abs/2612.03036v2).

The proofs port `tight_two_gft` from `Brproofs/Tight2.lean` in the ancillary files of that paper,
by the same author, and add the choice of `ε` for a given `ρ`. There the bound is derived from a
bound on welfare. Here it is proved for gains from trade directly.

## Tags

bilateral trade, reserve price, gains from trade, approximation guarantee, tightness
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace MathEconLib.BilateralTrade.BuyerOffer

/-! ### Laws on two points -/

/-- The law with mass `w` at `a` and mass `1 - w` at `b`. -/
private noncomputable def twoPointLaw (w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1) (a b : ℝ) :
    ValueDistribution :=
  ⟨bernoulliMeasure a b ⟨w, h0, h1⟩, inferInstance⟩

section twoPointLaw

variable {w : ℝ} {h0 : 0 ≤ w} {h1 : w ≤ 1} {a b : ℝ}

private theorem ae_twoPointLaw {P : ℝ → Prop} (ha : P a) (hb : P b) :
    ∀ᵐ x ∂(twoPointLaw w h0 h1 a b : Measure ℝ), P x := by
  change ∀ᵐ x ∂(bernoulliMeasure a b ⟨w, h0, h1⟩), P x
  rw [bernoulliMeasure_def, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure (by simpa [ae_dirac_eq] using ha) _,
    Measure.ae_smul_measure (by simpa [ae_dirac_eq] using hb) _⟩

private theorem integrable_twoPointLaw (g : ℝ → ℝ) :
    Integrable g (twoPointLaw w h0 h1 a b : Measure ℝ) :=
  integrable_bernoulliMeasure a b ⟨w, h0, h1⟩ g

private theorem integral_twoPointLaw (g : ℝ → ℝ) :
    ∫ x, g x ∂(twoPointLaw w h0 h1 a b : Measure ℝ) = w * g a + (1 - w) * g b := by
  change ∫ x, g x ∂(bernoulliMeasure a b ⟨w, h0, h1⟩) = w * g a + (1 - w) * g b
  rw [integral_bernoulliMeasure, smul_eq_mul, smul_eq_mul]

private theorem real_singleton_left (hab : a ≠ b) :
    (twoPointLaw w h0 h1 a b : Measure ℝ).real {a} = w := by
  rw [← integral_indicator_one (measurableSet_singleton a), integral_twoPointLaw]
  simp [hab.symm]

private theorem real_singleton_right (hab : a ≠ b) :
    (twoPointLaw w h0 h1 a b : Measure ℝ).real {b} = 1 - w := by
  rw [← integral_indicator_one (measurableSet_singleton b), integral_twoPointLaw]
  simp [hab]

/-- A property that holds almost surely holds at both points, if both have positive mass. -/
private theorem of_ae_twoPointLaw (hw0 : 0 < w) (hw1 : w < 1) (hab : a ≠ b) {P : ℝ → Prop}
    (h : ∀ᵐ x ∂(twoPointLaw w h0 h1 a b : Measure ℝ), P x) : P a ∧ P b := by
  have key : ∀ c, 0 < (twoPointLaw w h0 h1 a b : Measure ℝ).real {c} → P c := by
    intro c hc
    by_contra hP
    have hnull : (twoPointLaw w h0 h1 a b : Measure ℝ) {c} = 0 :=
      measure_mono_null (singleton_subset_iff.2 hP) (ae_iff.1 h)
    rw [measureReal_def, hnull, ENNReal.toReal_zero] at hc
    exact lt_irrefl _ hc
  exact ⟨key a (by rw [real_singleton_left hab]; exact hw0),
    key b (by rw [real_singleton_right hab]; linarith)⟩

end twoPointLaw

/-! ### The seller with cost `0` with probability `a` and cost `1` otherwise -/

section cost

variable {a : ℝ} {h0 : 0 ≤ a} {h1 : a ≤ 1}

private theorem ae_cost : ∀ᵐ c ∂(twoPointLaw a h0 h1 0 1 : Measure ℝ), c = 0 ∨ c = 1 :=
  ae_twoPointLaw (Or.inl rfl) (Or.inr rfl)

private theorem profit_cost (v p : ℝ) :
    profit (twoPointLaw a h0 h1 0 1) v (some p) =
      (v - p) * ((if 0 ≤ p then a else 0) + if 1 ≤ p then 1 - a else 0) := by
  rw [profit_some, cdf_of_ae_eq_or_eq zero_ne_one ae_cost, real_singleton_left zero_ne_one,
    real_singleton_right zero_ne_one]

private theorem gains_cost (v p : ℝ) :
    gains (twoPointLaw a h0 h1 0 1) v (some p) =
      (if 0 ≤ p then a * v else 0) + if 1 ≤ p then (1 - a) * (v - 1) else 0 := by
  rw [gains_some_of_ae_eq_or_eq zero_ne_one ae_cost, real_singleton_left zero_ne_one,
    real_singleton_right zero_ne_one, sub_zero]

private theorem firstBestGains_cost (v : ℝ) :
    firstBestGains (twoPointLaw a h0 h1 0 1) v = a * max v 0 + (1 - a) * max (v - 1) 0 := by
  rw [firstBestGains_of_ae_eq_or_eq zero_ne_one ae_cost, real_singleton_left zero_ne_one,
    real_singleton_right zero_ne_one, sub_zero]

/-- If the menu contains a price the high buyer prefers to the price `1`, her gains are
at most those from trading with the low cost. -/
private theorem gains_high_le {x h p : ℝ} {menu : Set ℝ} (ha0 : 0 < a) (hh : 1 < h)
    (hx1 : x < 1) (hp : p ∈ menu) (hp0 : 0 ≤ p) (hpx : p ≤ x)
    (hpref : h - 1 < (h - x) * a) {o : Offer}
    (ho : IsBestResponse (twoPointLaw a h0 h1 0 1) menu h o) :
    gains (twoPointLaw a h0 h1 0 1) h o ≤ a * h := by
  have hcmp := ho.profit_le (Offer.some_mem_allowed.2 hp)
  rw [profit_cost, ite_eq_left hp0, ite_eq_right (not_le.2 (hpx.trans_lt hx1)), add_zero] at hcmp
  have h₁ : (h - x) * a ≤ (h - p) * a :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left hpx h) ha0.le
  have hah : 0 ≤ a * h := mul_nonneg ha0.le (by linarith)
  cases o with
  | none => rw [gains_none]; exact hah
  | some q =>
    rw [profit_cost] at hcmp
    rw [gains_cost]
    split_ifs at hcmp ⊢ <;> linarith

/-- Without a feasible price between zero and her value, the low buyer has zero gains. -/
private theorem gains_low_eq_zero {x : ℝ} {menu : Set ℝ} (ha0 : 0 < a)
    (hm : ¬ ∃ p ∈ menu, p ∈ Icc 0 x) {o : Offer}
    (ho : IsBestResponse (twoPointLaw a h0 h1 0 1) menu x o) :
    gains (twoPointLaw a h0 h1 0 1) x o = 0 := by
  cases o with
  | none => rfl
  | some p =>
    by_cases hp0 : 0 ≤ p
    · exfalso
      have hp := Offer.some_mem_allowed.1 ho.mem_allowed
      have hxp : x < p := lt_of_not_ge fun h ↦ hm ⟨p, hp, hp0, h⟩
      have hmargin := sub_neg.mpr hxp
      have hneg := mul_neg_of_neg_of_pos hmargin ha0
      have hπ := ho.profit_nonneg
      rw [profit_cost, ite_eq_left hp0] at hπ
      split_ifs at hπ <;> linarith
    · rw [gains_cost, ite_eq_right hp0, ite_eq_right (show ¬ 1 ≤ p by linarith), add_zero]

/-- Under the reserve `0`, the price `0` is a best response whenever the price `1` is no better. -/
private theorem isBestResponse_reserve_zero {v : ℝ} (hv : 0 ≤ v) (hpref : v - 1 ≤ v * a) :
    IsBestResponse (twoPointLaw a h0 h1 0 1) (Ici 0) v (some 0) := by
  refine isBestResponse_iff.2 ⟨Offer.some_mem_allowed.2 self_mem_Ici, fun o ho ↦ ?_⟩
  rw [profit_cost v 0, ite_eq_left le_rfl, ite_eq_right (by norm_num), add_zero, sub_zero]
  have hva : 0 ≤ v * a := mul_nonneg hv h0
  cases o with
  | none => exact hva
  | some p =>
    have hp : (0 : ℝ) ≤ p := Offer.some_mem_allowed.1 ho
    have hpa : 0 ≤ p * a := mul_nonneg hp h0
    rw [profit_cost]
    split_ifs <;> linarith

/-- Under the reserve `1`, a buyer with value at most `1` stays out, and a buyer with a higher
value names the price `1`. -/
private theorem isBestResponse_reserve_one (v : ℝ) :
    IsBestResponse (twoPointLaw a h0 h1 0 1) (Ici 1) v (if 1 ≤ v then some 1 else none) := by
  split_ifs with hv
  · refine isBestResponse_iff.2 ⟨Offer.some_mem_allowed.2 self_mem_Ici, fun o ho ↦ ?_⟩
    rw [profit_cost v 1, ite_eq_left zero_le_one, ite_eq_left le_rfl]
    cases o with
    | none => rw [profit_none]; linarith
    | some p =>
      have hp : (1 : ℝ) ≤ p := Offer.some_mem_allowed.1 ho
      rw [profit_cost]
      split_ifs <;> linarith
  · refine isBestResponse_iff.2 ⟨Offer.none_mem_allowed _, fun o ho ↦ ?_⟩
    cases o with
    | none => exact le_rfl
    | some p =>
      have hp : (1 : ℝ) ≤ p := Offer.some_mem_allowed.1 ho
      rw [profit_cost, profit_none]
      split_ifs <;> linarith

end cost

/-! ### The instance with parameter `ε` -/

section sharp

variable {ε : ℝ}

/-- The seller: cost `0` with probability `ε` and cost `1` otherwise. -/
private noncomputable def sharpCost (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) : ValueDistribution :=
  twoPointLaw ε hε0.le (by linarith) 0 1

/-- The buyer: value `ε` with probability `1 - ε` and `1 + ε - ε ^ 2` with probability `ε`. -/
private noncomputable def sharpValue (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ValueDistribution :=
  twoPointLaw (1 - ε) (by linarith) (by linarith) ε (1 + ε - ε ^ 2)

private theorem one_lt_highValue (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) : 1 < 1 + ε - ε ^ 2 := by
  nlinarith [mul_pos hε0 (by linarith : (0 : ℝ) < 1 - ε)]

/-- The high buyer prefers every price in `[0, ε]` to the price `1`. -/
private theorem highValue_pref (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    1 + ε - ε ^ 2 - 1 < (1 + ε - ε ^ 2 - ε) * ε := by
  nlinarith [mul_pos (pow_pos hε0 2) (by linarith : (0 : ℝ) < 1 - ε)]

private theorem integral_sharpValue (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (g : ℝ → ℝ) :
    ∫ v, g v ∂(sharpValue ε hε0 hε1 : Measure ℝ) =
      (1 - ε) * g ε + (1 - (1 - ε)) * g (1 + ε - ε ^ 2) :=
  integral_twoPointLaw g

/-- The first-best expected gains of the instance. -/
private theorem integral_firstBestGains_sharp (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∫ v, firstBestGains (sharpCost ε hε0 hε1) v ∂(sharpValue ε hε0 hε1 : Measure ℝ) =
      ε ^ 2 * (3 - 2 * ε) := by
  have hh := one_lt_highValue hε0 hε1
  rw [integral_sharpValue, sharpCost, firstBestGains_cost, firstBestGains_cost,
    max_eq_left hε0.le, max_eq_right (by linarith : ε - 1 ≤ 0),
    max_eq_left (by linarith : (0 : ℝ) ≤ 1 + ε - ε ^ 2),
    max_eq_left (by linarith : (0 : ℝ) ≤ 1 + ε - ε ^ 2 - 1)]
  ring

/-- Every common price menu, with any selection of best responses, obtains at most
`ε ^ 2 * (2 - ε ^ 2)` on the instance. -/
private theorem integral_gains_sharp_le (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (menu : Set ℝ) {σ : ℝ → Offer}
    (hσ : ∀ᵐ v ∂(sharpValue ε hε0 hε1 : Measure ℝ),
      IsBestResponse (sharpCost ε hε0 hε1) menu v (σ v)) :
    ∫ v, gains (sharpCost ε hε0 hε1) v (σ v) ∂(sharpValue ε hε0 hε1 : Measure ℝ) ≤
      ε ^ 2 * (2 - ε ^ 2) := by
  have hh := one_lt_highValue hε0 hε1
  obtain ⟨hlow, hhigh⟩ := of_ae_twoPointLaw (by linarith : (0 : ℝ) < 1 - ε) (by linarith)
    (by linarith : ε ≠ 1 + ε - ε ^ 2) hσ
  rw [integral_sharpValue]
  rw [sharpCost] at hlow hhigh ⊢
  generalize σ ε = oL at hlow ⊢
  generalize σ (1 + ε - ε ^ 2) = oH at hhigh ⊢
  have hcost : ∀ᵐ c ∂(twoPointLaw ε hε0.le (by linarith) 0 1 : Measure ℝ), 0 ≤ c :=
    ae_twoPointLaw le_rfl zero_le_one
  have hLfb := gains_le_firstBestGains hcost ε oL
  have hHfb := gains_le_firstBestGains hcost (1 + ε - ε ^ 2) oH
  rw [firstBestGains_cost, max_eq_left hε0.le, max_eq_right (by linarith : ε - 1 ≤ 0)] at hLfb
  rw [firstBestGains_cost, max_eq_left (by linarith : (0 : ℝ) ≤ 1 + ε - ε ^ 2),
    max_eq_left (by linarith : (0 : ℝ) ≤ 1 + ε - ε ^ 2 - 1)] at hHfb
  have hε2 : 0 ≤ ε ^ 2 * (ε - ε ^ 2) :=
    mul_nonneg (sq_nonneg ε) (by nlinarith [mul_pos hε0 (by linarith : (0 : ℝ) < 1 - ε)])
  by_cases hm : ∃ p ∈ menu, p ∈ Icc 0 ε
  · -- The high buyer prefers the affordable offer to trading with both costs.
    obtain ⟨p, hp, hp0, hpε⟩ := hm
    have hH := gains_high_le hε0 hh (by linarith) hp hp0 hpε (highValue_pref hε0 hε1) hhigh
    have s₁ := mul_le_mul_of_nonneg_left hLfb (by linarith : (0 : ℝ) ≤ 1 - ε)
    have s₂ := mul_le_mul_of_nonneg_left hH (by linarith : (0 : ℝ) ≤ 1 - (1 - ε))
    have e : (1 - ε) * (ε * ε + (1 - ε) * 0) + (1 - (1 - ε)) * (ε * (1 + ε - ε ^ 2)) =
        ε ^ 2 * (2 - ε ^ 2) := by ring
    linarith
  · -- The low buyer stays out or names a price with zero acceptance probability.
    have hL := gains_low_eq_zero hε0 hm hlow
    have s₂ := mul_le_mul_of_nonneg_left hHfb (by linarith : (0 : ℝ) ≤ 1 - (1 - ε))
    have e : (1 - (1 - ε)) * (ε * (1 + ε - ε ^ 2) + (1 - ε) * (1 + ε - ε ^ 2 - 1)) =
        ε ^ 2 * (2 - ε ^ 2) - ε ^ 2 * (ε - ε ^ 2) := by ring
    rw [hL, mul_zero, zero_add]
    linarith

/-- The seller costs are `0` and `1` with probabilities `ε` and `1 - ε`. The buyer values are `ε`
and `1 + ε - ε ^ 2` with probabilities `1 - ε` and `ε`. Every common buyer price menu obtains at
most `ε ^ 2 * (2 - ε ^ 2)` in expected gains for every selection of offers that is a best response
almost surely under the buyer's law. -/
theorem integral_gains_le_of_bernoulli_laws (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {costLaw valueLaw : ValueDistribution}
    (hcost : (costLaw : Measure ℝ) = bernoulliMeasure 0 1 ⟨ε, hε0.le, by linarith⟩)
    (hvalue : (valueLaw : Measure ℝ) =
      bernoulliMeasure ε (1 + ε - ε ^ 2) ⟨1 - ε, by linarith, by linarith⟩)
    (menu : Set ℝ) {σ : ℝ → Offer}
    (hσ : ∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw menu v (σ v)) :
    ∫ v, gains costLaw v (σ v) ∂(valueLaw : Measure ℝ) ≤ ε ^ 2 * (2 - ε ^ 2) := by
  have hc : costLaw = sharpCost ε hε0 hε1 :=
    ProbabilityMeasure.toMeasure_injective hcost
  have hv : valueLaw = sharpValue ε hε0 hε1 :=
    ProbabilityMeasure.toMeasure_injective hvalue
  rw [hc, hv] at hσ ⊢
  exact integral_gains_sharp_le hε0 hε1 menu hσ

/-- A parameter for which the instance stays below the ratio `ρ`. -/
private theorem exists_parameter {ρ : ℝ} (hρ : 2 / 3 < ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ε ^ 2 * (2 - ε ^ 2) ≤ ρ * (ε ^ 2 * (3 - 2 * ε)) := by
  obtain ⟨ε, hε0, hε1, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 2 - ε ^ 2 ≤ ρ * (3 - 2 * ε) := by
    rcases le_or_gt 1 ρ with h | h
    · exact ⟨1 / 2, by norm_num, le_rfl, by norm_num; linarith⟩
    · refine ⟨(3 * ρ - 2) / 2, by linarith, by linarith, ?_⟩
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * ρ - 2) (by linarith : (0 : ℝ) ≤ 1 - ρ),
        sq_nonneg ((3 * ρ - 2) / 2)]
  exact ⟨ε, hε0, hε1, by nlinarith [mul_le_mul_of_nonneg_left hε (sq_nonneg ε)]⟩

end sharp

/-! ### The constant two thirds cannot be improved -/

/-- For every `ρ > 2 / 3` there are a two-cost seller and a buyer law with positive, integrable
first-best gains such that every common buyer price menu obtains at most `ρ` times the first best.
Realized gains are integrable and satisfy the bound for every selection of offers that is a
best response for almost every value under the buyer's law. -/
theorem exists_forall_menu_integral_gains_le {ρ : ℝ} (hρ : 2 / 3 < ρ) :
    ∃ costLaw valueLaw : ValueDistribution,
      (∀ᵐ c ∂(costLaw : Measure ℝ), c = 0 ∨ c = 1) ∧
      Integrable (firstBestGains costLaw) (valueLaw : Measure ℝ) ∧
      0 < ∫ v, firstBestGains costLaw v ∂(valueLaw : Measure ℝ) ∧
      ∀ (menu : Set ℝ) (σ : ℝ → Offer),
        (∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw menu v (σ v)) →
          Integrable (fun v ↦ gains costLaw v (σ v)) (valueLaw : Measure ℝ) ∧
          (∫ v, gains costLaw v (σ v) ∂(valueLaw : Measure ℝ)) ≤
            ρ * ∫ v, firstBestGains costLaw v ∂(valueLaw : Measure ℝ) := by
  obtain ⟨ε, hε0, hε1, hε⟩ := exists_parameter hρ
  refine ⟨sharpCost ε hε0 hε1, sharpValue ε hε0 hε1, ae_cost, integrable_twoPointLaw _, ?_,
    fun menu σ hσ ↦ ⟨integrable_twoPointLaw _, ?_⟩⟩
  · rw [integral_firstBestGains_sharp]
    exact mul_pos (pow_pos hε0 2) (by linarith)
  · rw [integral_firstBestGains_sharp]
    exact (integral_gains_sharp_le hε0 hε1 menu hσ).trans hε

/-- **Bellam (2026), Theorem 1, the upper bound.** For every `ρ > 2 / 3` there are a two-cost
seller and a buyer law, with positive and integrable first-best gains, such that every reserve
obtains at most `ρ` times the first-best expected gains from trade, for every selection of offers
that is a best response for almost every value under the buyer's law. -/
theorem exists_forall_reserve_integral_gains_le {ρ : ℝ} (hρ : 2 / 3 < ρ) :
    ∃ costLaw valueLaw : ValueDistribution,
      (∀ᵐ c ∂(costLaw : Measure ℝ), c = 0 ∨ c = 1) ∧
      Integrable (firstBestGains costLaw) (valueLaw : Measure ℝ) ∧
      0 < ∫ v, firstBestGains costLaw v ∂(valueLaw : Measure ℝ) ∧
      ∀ (r : ℝ) (σ : ℝ → Offer),
        (∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici r) v (σ v)) →
          ∫ v, gains costLaw v (σ v) ∂(valueLaw : Measure ℝ) ≤
            ρ * ∫ v, firstBestGains costLaw v ∂(valueLaw : Measure ℝ) := by
  obtain ⟨costLaw, valueLaw, hcost, hfb, hpos, hmenu⟩ := exists_forall_menu_integral_gains_le hρ
  exact ⟨costLaw, valueLaw, hcost, hfb, hpos, fun r σ hσ ↦ (hmenu (Ici r) σ hσ).2⟩

/-- **The constant in the two-thirds bound is sharp.** For every `ρ > 2 / 3` there is an instance
that satisfies every hypothesis of `two_thirds_mul_firstBestGains_le_max`, with costs `0` and `1`,
on which the better of the two reserves obtains strictly less than `ρ` times the first-best
expected gains from trade. -/
theorem exists_max_integral_gains_lt {ρ : ℝ} (hρ : 2 / 3 < ρ) :
    ∃ (costLaw valueLaw : ValueDistribution) (σL σH : ℝ → Offer),
      (∀ᵐ c ∂(costLaw : Measure ℝ), c = 0 ∨ c = 1) ∧
      (∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici 0) v (σL v)) ∧
      (∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici 1) v (σH v)) ∧
      Integrable (firstBestGains costLaw) (valueLaw : Measure ℝ) ∧
      Integrable (fun v ↦ gains costLaw v (σL v)) (valueLaw : Measure ℝ) ∧
      Integrable (fun v ↦ gains costLaw v (σH v)) (valueLaw : Measure ℝ) ∧
      max (∫ v, gains costLaw v (σL v) ∂(valueLaw : Measure ℝ))
          (∫ v, gains costLaw v (σH v) ∂(valueLaw : Measure ℝ)) <
        ρ * ∫ v, firstBestGains costLaw v ∂(valueLaw : Measure ℝ) := by
  obtain ⟨ε, hε0, hε1, hε⟩ := exists_parameter (by linarith : 2 / 3 < (ρ + 2 / 3) / 2)
  have hh := one_lt_highValue hε0 hε1
  have hpref := highValue_pref hε0 hε1
  have hεε : 0 ≤ ε * ε := mul_nonneg hε0.le hε0.le
  -- Best responses under the two reserves of the lower bound.
  have hL : ∀ᵐ v ∂(sharpValue ε hε0 hε1 : Measure ℝ),
      IsBestResponse (sharpCost ε hε0 hε1) (Ici 0) v ((fun _ ↦ some 0 : ℝ → Offer) v) :=
    ae_twoPointLaw (isBestResponse_reserve_zero hε0.le (by linarith))
      (isBestResponse_reserve_zero (by linarith) (by nlinarith))
  have hH : ∀ᵐ v ∂(sharpValue ε hε0 hε1 : Measure ℝ),
      IsBestResponse (sharpCost ε hε0 hε1) (Ici 1) v
        ((fun v ↦ if 1 ≤ v then some 1 else none : ℝ → Offer) v) :=
    ae_twoPointLaw (isBestResponse_reserve_one _) (isBestResponse_reserve_one _)
  have hpos : 0 < ε ^ 2 * (3 - 2 * ε) := mul_pos (pow_pos hε0 2) (by linarith)
  refine ⟨sharpCost ε hε0 hε1, sharpValue ε hε0 hε1, fun _ ↦ some 0,
    fun v ↦ if 1 ≤ v then some 1 else none, ae_cost, hL, hH, integrable_twoPointLaw _,
    integrable_twoPointLaw _, integrable_twoPointLaw _, ?_⟩
  rw [integral_firstBestGains_sharp]
  have hLle := integral_gains_sharp_le hε0 hε1 (Ici 0) hL
  have hHle := integral_gains_sharp_le hε0 hε1 (Ici 1) hH
  refine (max_le hLle hHle).trans_lt (hε.trans_lt ?_)
  exact mul_lt_mul_of_pos_right (by linarith) hpos

end MathEconLib.BilateralTrade.BuyerOffer
