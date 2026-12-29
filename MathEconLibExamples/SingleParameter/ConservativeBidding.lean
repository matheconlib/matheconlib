/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.ValueDistribution.UniformPricing
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Negative external pseudo-regret with revenue above the monopoly benchmark

A single buyer faces two deterministic first-price reserves, first `1/2`, then `1/4`.
Action `i : Fin 3` bids `i / 4`. Ties win, the winner pays her bid and losing costs
nothing. Each round uses the uniform value law on `[0, 1]`. We integrate each round
separately: the average of these expectations needs no joint law.

The two rules are fixed in advance, not selected after observing the current reserve.
In the first round the buyer bids `1/2` above `1/2` and zero otherwise. In the second
she moves up the grid at `1/4` and `2/3`, keeping the lower bid at equality. Neither
rule overbids. A comparator may overbid but must use **one** measurable value-to-action
map in both rounds. Its best cutoffs are `1/4` and `3/4`.

`exists_conservative_separation` shows that the best fixed map falls short of played
utility by `1/192` per round, even though average payment exceeds the best posted-price
revenue on `[0, 1]` by `1/96`.

`exists_conservative_cutoff_family` varies the second rule's cutoff for the top bid.
Both strict comparisons hold exactly when that cutoff is in `(5/8, 3/4)`.

## Source and scope

Yuanhongde Wang (2026), *Exact Horizon-Free Myerson Revenue Caps and Regret Separations
in Strategically Robust Bidding*, §4, Theorem 7, conservative witness in Table 1.
[Preprint](https://doi.org/10.5281/zenodo.24940178) and
[Lean source](https://github.com/zianyan233/exact-myerson-cap-bidding).
The source's `three_bid_separation` evaluates rational surplus formulas. Here we derive
the expectations from the auction rules and optimize over all measurable fixed maps.
This is only the three-bid sufficiency example, not minimality, the binary witness,
a learning guarantee or a cap against adaptive sellers.
-/

noncomputable section

namespace MathEconLibExamples.SingleParameter.ConservativeBidding

open MathEconLib MathEconLib.ValueDistribution MeasureTheory Set

private abbrev prior := uniformInterval 0 1 zero_lt_one

private def bid (i : Fin 3) : ℝ := i.val / 4

private def auction (r : ℝ) (s : ℝ → Fin 3) : SingleParameterProblem (Fin 3) where
  lowestType := 0
  highestType := 1
  allocation i := if r ≤ bid i then 1 else 0
  allocation_range i := by split <;> simp
  payment i := if r ≤ bid i then bid i else 0
  strategy := s

-- At either cutoff choose the lower action. Equal cutoffs skip the middle bid.
private def rule (l t v : ℝ) : Fin 3 := if v ≤ l then 0 else if v ≤ t then 1 else 2

private theorem measurable_rule (l t : ℝ) : Measurable (rule l t) :=
  Measurable.ite measurableSet_Iic measurable_const
    (Measurable.ite measurableSet_Iic measurable_const measurable_const)

private theorem integrable_affine (a b : Fin 3 → ℝ) {s : ℝ → Fin 3} (hs : Measurable s) :
    Integrable (fun v ↦ v * a (s v) - b (s v)) (prior : Measure ℝ) := by
  obtain ⟨C, hC⟩ := (finite_range fun i ↦ |a i| + |b i|).bddAbove
  have ha := (measurable_of_finite a).comp hs
  have hb := (measurable_of_finite b).comp hs
  apply (integrable_const C).mono' ((measurable_id.mul ha).sub hb).aestronglyMeasurable
  filter_upwards [uniformInterval_supported 0 1 zero_lt_one] with v hv
  rw [Real.norm_eq_abs]
  refine (abs_sub _ _).trans (le_trans ?_ (hC (mem_range_self (s v))))
  change |v * a (s v)| + |b (s v)| ≤ _
  rw [abs_mul, abs_of_nonneg hv.1]
  exact add_le_add_left (mul_le_of_le_one_left (abs_nonneg _) hv.2) _

private theorem prior_measure : (prior : Measure ℝ) = volume.restrict (Icc 0 1) := by
  simp [prior, toMeasure_uniformInterval, ProbabilityTheory.cond, Real.volume_Icc]

private def area (x y a b : ℝ) := (y ^ 2 - x ^ 2) / 2 * a - (y - x) * b

-- A common integral for utilities and payments. Cutoff points have zero uniform mass.
private theorem integral_rule (a b : Fin 3 → ℝ) {l t : ℝ}
    (hl : 0 ≤ l) (hlt : l ≤ t) (ht : t ≤ 1) :
    (∫ v, v * a (rule l t v) - b (rule l t v) ∂(prior : Measure ℝ)) =
      area 0 l (a 0) (b 0) + area l t (a 1) (b 1) + area t 1 (a 2) (b 2) := by
  let f := fun v ↦ v * a (rule l t v) - b (rule l t v)
  have hi : IntegrableOn f (Icc 0 1) volume := by
    rw [IntegrableOn, ← prior_measure]
    exact integrable_affine a b (measurable_rule l t)
  have sub {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
      IntervalIntegrable f volume x y :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr
      (hi.mono_set (Icc_subset_Icc hx hy))
  have segment {x y : ℝ} (hxy : x ≤ y) (i : Fin 3)
      (hr : ∀ v ∈ Ioo x y, rule l t v = i) :
      (∫ v in x..y, f v) = area x y (a i) (b i) := by
    calc
      _ = ∫ v in x..y, v * a i - b i := by
        apply intervalIntegral.integral_congr_Ioo_of_le hxy
        intro v hv
        simp only [f, hr v hv]
      _ = _ := by
        rw [intervalIntegral.integral_sub
          ((show Continuous (fun v : ℝ ↦ v * a i) by fun_prop).intervalIntegrable _ _)
          (intervalIntegrable_const), intervalIntegral.integral_mul_const,
          integral_id, intervalIntegral.integral_const, smul_eq_mul]
        rfl
  have h0t := hl.trans hlt
  have hl1 := hlt.trans ht
  rw [prior_measure, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  change (∫ v in (0 : ℝ)..1, f v) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (sub le_rfl h0t ht) (sub h0t ht le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals
      (sub le_rfl hl hl1) (sub hl hlt ht),
    segment hl 0 (fun v hv ↦ by simp [rule, hv.2.le]),
    segment hlt 1 (fun v hv ↦ by simp [rule, not_le.mpr hv.1, hv.2.le]),
    segment ht 2 (fun v hv ↦ by
      simp [rule, not_le.mpr hv.1, not_le.mpr (hlt.trans_lt hv.1)])]

private abbrev high := auction (1 / 2) (rule (1 / 2) (1 / 2))
private abbrev low := auction (1 / 4) (rule (1 / 4) (2 / 3))
private abbrev best := rule (1 / 4) (3 / 4)

private def average (P Q : SingleParameterProblem (Fin 3)) : ℝ :=
  ((∫ v, P.U v ∂(prior : Measure ℝ)) + ∫ v, Q.U v ∂(prior : Measure ℝ)) / 2

private theorem payment_rule (r : ℝ) {l t : ℝ}
    (hl : 0 ≤ l) (hlt : l ≤ t) (ht : t ≤ 1) :
    let p := (auction r (rule l t)).payment
    prior.expectedPayment (auction r (rule l t)) =
      l * p 0 + (t - l) * p 1 + (1 - t) * p 2 := by
  let p := (auction r (rule l t)).payment
  -- Payment is the affine integrand with zero slope and intercept p.
  have h := integral_rule (fun _ ↦ 0) (fun i ↦ -p i) hl hlt ht
  simp only [area, mul_zero, zero_sub, neg_neg, sub_zero, mul_neg] at h
  exact h

private theorem played_payment :
    (prior.expectedPayment high + prior.expectedPayment low) / 2 = 25 / 96 := by
  rw [payment_rule _ (by norm_num) (by norm_num) (by norm_num),
    payment_rule _ (by norm_num) (by norm_num) (by norm_num)]
  norm_num [auction, bid]

private theorem utility_rule (r : ℝ) {l t : ℝ}
    (hl : 0 ≤ l) (hlt : l ≤ t) (ht : t ≤ 1) :
    let P := auction r (rule l t)
    (∫ v, P.U v ∂(prior : Measure ℝ)) =
      area 0 l (P.allocation 0) (P.payment 0) +
      area l t (P.allocation 1) (P.payment 1) +
      area t 1 (P.allocation 2) (P.payment 2) :=
  integral_rule (auction r (rule l t)).allocation (auction r (rule l t)).payment hl hlt ht

private theorem played_utility : average high low = 31 / 192 := by
  rw [average, utility_rule _ (by norm_num) (by norm_num) (by norm_num),
    utility_rule _ (by norm_num) (by norm_num) (by norm_num)]
  norm_num [area, auction, bid]

private theorem best_utility :
    average (high.withStrategy best) (low.withStrategy best) = 5 / 32 := by
  change average (auction (1 / 2) best) (auction (1 / 4) best) = _
  rw [average, utility_rule _ (by norm_num) (by norm_num) (by norm_num),
    utility_rule _ (by norm_num) (by norm_num) (by norm_num)]
  norm_num [area, auction, bid]

-- The fixed action has total payoff 0, v - 1/4, or 2v - 1.
private theorem best_pointwise (v : ℝ) (i : Fin 3) :
    high.payoff v i + low.payoff v i ≤ high.payoff v (best v) + low.payoff v (best v) := by
  unfold best rule
  split_ifs <;> fin_cases i <;> norm_num [high, low, auction, bid] <;> linarith

private theorem average_le {s : ℝ → Fin 3} (hs : Measurable s) :
    average (high.withStrategy s) (low.withStrategy s) ≤ 5 / 32 := by
  rw [← best_utility]
  unfold average
  apply div_le_div_of_nonneg_right _ (by norm_num)
  -- Both rounds have the same marginal law, so we can integrate the pointwise sum.
  have integrable (P : SingleParameterProblem (Fin 3)) {u : ℝ → Fin 3} (hu : Measurable u) :
      Integrable (P.withStrategy u).U (prior : Measure ℝ) :=
    integrable_affine P.allocation P.payment hu
  have hb : Measurable best := measurable_rule _ _
  rw [← integral_add (integrable high hs) (integrable low hs),
    ← integral_add (integrable high hb) (integrable low hb)]
  exact integral_mono ((integrable high hs).add (integrable low hs))
    ((integrable high hb).add (integrable low hb)) fun v ↦ best_pointwise v (s v)

private theorem posted_optimum :
    IsGreatest ((fun p ↦ prior.sellerProfit
      (SingleParameterProblem.postedPriceProblem 0 1 p) 0 0) '' Icc 0 1) (1 / 4) := by
  have h := isMaxOn_sellerProfit_uniformInterval 0 1 zero_lt_one 0 0
  have hm : (1 + (0 : ℝ)) / 2 ∈ Icc (0 : ℝ) 1 := by norm_num
  rw [uniformOptimalPrice_eq_peak 0 1 0 hm] at h
  have he := sellerProfit_uniformInterval 0 1 zero_lt_one _ 0 0 hm
  norm_num at he h
  refine ⟨⟨1 / 2, by norm_num, he⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (h hp).trans_eq he

private theorem rule_mono (l t : ℝ) : Monotone (rule l t) := by
  intro x y hxy
  unfold rule
  split_ifs <;> first | decide | linarith

private theorem conservative {l t : ℝ} (hl : 1 / 4 ≤ l) (ht : 1 / 2 ≤ t)
    (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : bid (rule l t v) ≤ v := by
  unfold rule
  split_ifs <;> norm_num [bid] <;> linarith [hv.1]

/-- In two first-price rounds, the greatest expected gain from switching to a common
rule is negative. Even the best posted price earns strictly less than average payment.
Both extrema are attained; the gain and the revenue difference are per round. -/
public theorem exists_conservative_separation :
    let D := uniformInterval 0 1 zero_lt_one
    let amount := fun i : Fin 3 ↦ (i.val : ℝ) / 4
    let roundAt := fun (r : ℝ) (P : SingleParameterProblem (Fin 3)) ↦
      P.lowestType = 0 ∧ P.highestType = 1 ∧
      (∀ i, P.allocation i = (if r ≤ amount i then 1 else 0) ∧
        P.payment i = if r ≤ amount i then amount i else 0) ∧
      Measurable P.strategy ∧ Monotone P.strategy ∧
      ∀ v ∈ Icc (0 : ℝ) 1, amount (P.strategy v) ≤ v
    let utility := fun P Q : SingleParameterProblem (Fin 3) ↦
      ((∫ v, P.U v ∂(D : Measure ℝ)) + ∫ v, Q.U v ∂(D : Measure ℝ)) / 2
    ∃ P Q, roundAt (1 / 2) P ∧ roundAt (1 / 4) Q ∧
      utility P Q = 31 / 192 ∧
      IsGreatest ((fun s ↦ utility (P.withStrategy s) (Q.withStrategy s) - utility P Q) ''
        {s | Measurable s}) (-(1 / 192)) ∧
      IsGreatest ((fun p ↦ D.sellerProfit
        (SingleParameterProblem.postedPriceProblem 0 1 p) 0 0) '' Icc 0 1) (1 / 4) ∧
      (D.expectedPayment P + D.expectedPayment Q) / 2 - 1 / 4 = 1 / 96 := by
  refine ⟨high, low, ⟨rfl, rfl, fun _ ↦ ⟨rfl, rfl⟩, measurable_rule _ _, rule_mono _ _,
    conservative (by norm_num) (by norm_num)⟩,
    ⟨rfl, rfl, fun _ ↦ ⟨rfl, rfl⟩, measurable_rule _ _, rule_mono _ _,
      conservative (by norm_num) (by norm_num)⟩, played_utility, ?_, posted_optimum, ?_⟩
  · refine ⟨⟨best, measurable_rule _ _, ?_⟩, ?_⟩
    · change average (high.withStrategy best) (low.withStrategy best) - average high low = _
      rw [best_utility, played_utility]
      norm_num
    · rintro _ ⟨s, hs, rfl⟩
      change average (high.withStrategy s) (low.withStrategy s) - average high low ≤ _
      linarith [average_le (s := s) hs, played_utility]
  · change (prior.expectedPayment high + prior.expectedPayment low) / 2 - 1 / 4 = _
    rw [played_payment]
    norm_num

private theorem cutoff_utility {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) :
    average high (auction (1 / 4) (rule (1 / 4) t)) = 5 / 64 + t / 8 := by
  have hlt : 1 / 4 ≤ t := (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans ht.1
  rw [average, utility_rule _ (by norm_num) (by norm_num) (by norm_num),
    utility_rule _ (by norm_num) hlt ht.2]
  norm_num [area, auction, bid]
  ring

private theorem cutoff_payment {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) :
    (prior.expectedPayment high +
      prior.expectedPayment (auction (1 / 4) (rule (1 / 4) t))) / 2 = 11 / 32 - t / 8 := by
  have hlt : 1 / 4 ≤ t := (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans ht.1
  rw [payment_rule _ (by norm_num) (by norm_num) (by norm_num),
    payment_rule _ (by norm_num) hlt ht.2]
  norm_num [auction, bid]
  ring

/-- On the same two-reserve path, moving the low-reserve cutoff for the top bid to
`t ∈ [1/2, 1]` raises utility and lowers payment by equal amounts as `t` increases.
The best fixed rule earns `5/32` per round and the best posted price earns `1/4`.
Played utility and payment exceed those respective benchmarks exactly when
`5/8 < t < 3/4`. -/
public theorem exists_conservative_cutoff_family (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) 1) :
    let D := uniformInterval 0 1 zero_lt_one
    let amount := fun i : Fin 3 ↦ (i.val : ℝ) / 4
    let roundAt := fun (r : ℝ) (P : SingleParameterProblem (Fin 3)) ↦
      P.lowestType = 0 ∧ P.highestType = 1 ∧
      (∀ i, P.allocation i = (if r ≤ amount i then 1 else 0) ∧
        P.payment i = if r ≤ amount i then amount i else 0) ∧
      Measurable P.strategy ∧ Monotone P.strategy ∧
      ∀ v ∈ Icc (0 : ℝ) 1, amount (P.strategy v) ≤ v
    let utility := fun P Q : SingleParameterProblem (Fin 3) ↦
      ((∫ v, P.U v ∂(D : Measure ℝ)) + ∫ v, Q.U v ∂(D : Measure ℝ)) / 2
    let payment := fun P Q : SingleParameterProblem (Fin 3) ↦
      (D.expectedPayment P + D.expectedPayment Q) / 2
    ∃ P Q, roundAt (1 / 2) P ∧ roundAt (1 / 4) Q ∧
      (∀ v, P.strategy v = if v ≤ 1 / 2 then 0 else 2) ∧
      (∀ v, Q.strategy v = if v ≤ 1 / 4 then 0 else if v ≤ t then 1 else 2) ∧
      utility P Q = 5 / 64 + t / 8 ∧
      IsGreatest ((fun s ↦ utility (P.withStrategy s) (Q.withStrategy s)) '' {s | Measurable s})
        (5 / 32) ∧
      IsGreatest ((fun p ↦ D.sellerProfit
        (SingleParameterProblem.postedPriceProblem 0 1 p) 0 0) '' Icc 0 1) (1 / 4) ∧
      payment P Q = 11 / 32 - t / 8 ∧
      ((5 / 32 < utility P Q ∧ 1 / 4 < payment P Q) ↔ 5 / 8 < t ∧ t < 3 / 4) := by
  refine ⟨high, auction (1 / 4) (rule (1 / 4) t),
    ⟨rfl, rfl, fun _ ↦ ⟨rfl, rfl⟩, measurable_rule _ _, rule_mono _ _,
      conservative (by norm_num) (by norm_num)⟩,
    ⟨rfl, rfl, fun _ ↦ ⟨rfl, rfl⟩, measurable_rule _ _, rule_mono _ _,
      conservative (by norm_num) ht.1⟩,
    ?_, fun _ ↦ rfl, cutoff_utility ht, ?_, posted_optimum, cutoff_payment ht, ?_⟩
  · intro v
    change rule (1 / 2) (1 / 2) v = _
    unfold rule
    split_ifs <;> rfl
  · change IsGreatest
      ((fun s ↦ average (high.withStrategy s) (low.withStrategy s)) '' {s | Measurable s}) _
    refine ⟨⟨best, measurable_rule _ _, best_utility⟩, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact average_le hs
  · change ((5 / 32 < average high (auction (1 / 4) (rule (1 / 4) t)) ∧
      1 / 4 < (prior.expectedPayment high +
        prior.expectedPayment (auction (1 / 4) (rule (1 / 4) t))) / 2) ↔ _)
    rw [cutoff_utility ht, cutoff_payment ht]
    constructor <;> rintro ⟨hU, hR⟩ <;> exact ⟨by linarith, by linarith⟩

end MathEconLibExamples.SingleParameter.ConservativeBidding
