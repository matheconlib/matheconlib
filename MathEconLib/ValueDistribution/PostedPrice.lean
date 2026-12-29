/-
Copyright (c) 2026 Bo Cowgill, Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill, Yuanhongde Wang
-/
module

public import MathEconLib.SingleParameter.PostedPrice
public import MathEconLib.ValueDistribution.Demand
public import MathEconLib.ValueDistribution.SingleParameter

public import Mathlib.Order.Filter.Extr

/-!
# Distributional Posted Pricing

This file combines the deterministic `postedPriceProblem` with a separately
supplied `ValueDistribution`. It derives expected allocation, expected payment,
and seller profit from the probability that the buyer's value reaches the
posted price.

The buyer purchases when `price ≤ value`, so demand includes any probability
mass exactly at the price. The results require neither bounded support nor a
density. An unconditional acquisition cost cancels from price comparisons, so
changing it preserves optimality over any fixed feasible price set.
Characterizing optimal prices by derivatives or virtual surplus belongs to
later layers.
-/

namespace MathEconLib

@[expose] public section

open MeasureTheory Set
open SingleParameterProblem

namespace ValueDistribution

/-- Expected allocation at a posted price is the probability that the buyer's
value is at least the price. -/
theorem expectedAllocation_postedPriceProblem
    (D : ValueDistribution) (lowestType highestType price : ℝ) :
    D.expectedAllocation
        (postedPriceProblem lowestType highestType price) =
      D.probAtLeast price := by
  rw [expectedAllocation]
  simp_rw [postedPriceProblem_q]
  have hintegrand :
      (fun value : ℝ => if price ≤ value then (1 : ℝ) else 0) =
        (Ici price).indicator (1 : ℝ → ℝ) := by
    funext value
    simp [Set.indicator]
  rw [hintegrand, integral_indicator_one measurableSet_Ici, probAtLeast,
    ← D.measureReal_eq_coe_coeFn]

/-- Expected payment at a posted price is the price multiplied by the
probability of purchase. -/
theorem expectedPayment_postedPriceProblem
    (D : ValueDistribution) (lowestType highestType price : ℝ) :
    D.expectedPayment
        (postedPriceProblem lowestType highestType price) =
      price * D.probAtLeast price := by
  rw [expectedPayment]
  have hintegrand :
      (fun value : ℝ =>
        (postedPriceProblem lowestType highestType price).payment
          ((postedPriceProblem lowestType highestType price).strategy value)) =
      (fun value : ℝ =>
        price * (postedPriceProblem lowestType highestType price).q value) := by
    funext value
    by_cases hprice : price ≤ value
    all_goals
      simp [postedPriceProblem, PurchaseDecision.allocation,
        PurchaseDecision.payment, q, hprice]
  rw [hintegrand, integral_const_mul]
  change price * D.expectedAllocation
      (postedPriceProblem lowestType highestType price) =
    price * D.probAtLeast price
  rw [D.expectedAllocation_postedPriceProblem]

/-- Seller profit at a posted price is the continuation value minus the
acquisition cost, plus the margin over continuation value multiplied by the
probability of purchase. -/
theorem sellerProfit_postedPriceProblem
    (D : ValueDistribution) (lowestType highestType price : ℝ)
    (continuationValue acquisitionCost : ℝ) :
    D.sellerProfit
        (postedPriceProblem lowestType highestType price)
        continuationValue acquisitionCost =
      continuationValue - acquisitionCost +
        (price - continuationValue) * D.probAtLeast price := by
  rw [sellerProfit, D.expectedPayment_postedPriceProblem,
    D.expectedAllocation_postedPriceProblem]
  ring

/-- With zero continuation value and zero acquisition cost, posted-price
seller profit is the familiar price-times-demand revenue formula. -/
theorem sellerProfit_postedPriceProblem_zero
    (D : ValueDistribution) (lowestType highestType price : ℝ) :
    D.sellerProfit
        (postedPriceProblem lowestType highestType price) 0 0 =
      price * D.probAtLeast price := by
  simpa using
    (D.sellerProfit_postedPriceProblem lowestType highestType price 0 0)

/-- The unconditional acquisition cost cancels when comparing two posted
prices. Thus the profit difference depends only on the two margins over the
continuation value and their associated demands. -/
theorem sellerProfit_postedPriceProblem_sub
    (D : ValueDistribution) (lowestType highestType price₁ price₂ : ℝ)
    (continuationValue acquisitionCost : ℝ) :
    D.sellerProfit
          (postedPriceProblem lowestType highestType price₁)
          continuationValue acquisitionCost -
        D.sellerProfit
          (postedPriceProblem lowestType highestType price₂)
          continuationValue acquisitionCost =
      (price₁ - continuationValue) * D.probAtLeast price₁ -
        (price₂ - continuationValue) * D.probAtLeast price₂ := by
  rw [D.sellerProfit_postedPriceProblem,
    D.sellerProfit_postedPriceProblem]
  ring

/-- Changing an unconditional acquisition cost leaves posted-price optimality
unchanged over any fixed set of allowed prices. The distribution and
continuation value are held fixed. This does not assert that the decision
to approach the buyer is unaffected by the cost. -/
theorem isMaxOn_sellerProfit_postedPriceProblem_acquisitionCost_iff
    (D : ValueDistribution) (lowestType highestType : ℝ) (prices : Set ℝ)
    (price continuationValue acquisitionCost₁ acquisitionCost₂ : ℝ) :
    IsMaxOn
        (fun candidatePrice ↦
          D.sellerProfit (postedPriceProblem lowestType highestType candidatePrice)
            continuationValue acquisitionCost₁)
        prices price ↔
      IsMaxOn
        (fun candidatePrice ↦
          D.sellerProfit (postedPriceProblem lowestType highestType candidatePrice)
            continuationValue acquisitionCost₂)
        prices price := by
  simp only [isMaxOn_iff]
  constructor <;> intro hmax candidatePrice hcandidatePrice
  all_goals
    apply sub_nonneg.mp
    simpa only [D.sellerProfit_postedPriceProblem_sub] using
      (sub_nonneg.mpr (hmax candidatePrice hcandidatePrice))

/-! ## Attainment on closed price menus -/

open Filter Topology

-- With purchase at equality, the limit from below includes the atom at the price.
private theorem tendsto_probAtLeast_nhdsLT (D : ValueDistribution) (p : ℝ) :
    Tendsto D.probAtLeast (𝓝[<] p) (𝓝 (D.probAtLeast p)) := by
  have htail : (⋂ q < p, Ici q) = Ici p := by
    ext v
    simp only [mem_iInter, mem_Ici, forall_lt_imp_le_iff_le_of_dense]
  have h : Tendsto (fun q : ℝ ↦ (D : Measure ℝ) (Ici q)) (𝓝[<] p)
      (𝓝 ((D : Measure ℝ) (⋂ q < p, Ici q))) :=
    tendsto_measure_biInter_gt (ι := ℝᵒᵈ) (a := p) (s := fun q ↦ Ici (OrderDual.ofDual q))
      (fun _ _ ↦ measurableSet_Ici.nullMeasurableSet)
      (fun _ _ _ hij ↦ Ici_subset_Ici.mpr hij)
      ⟨OrderDual.toDual (p - 1), sub_lt_self p zero_lt_one, measure_ne_top _ _⟩
  rw [htail] at h
  simp only [probAtLeast, ← D.measureReal_eq_coe_coeFn, Measure.real]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h

private theorem upperSemicontinuousOn_margin_mul_probAtLeast
    (D : ValueDistribution) (c : ℝ) {s : Set ℝ} (hs : s ⊆ Ici c) :
    UpperSemicontinuousOn (fun p ↦ (p - c) * D.probAtLeast p) s := by
  intro p hp b hb
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  rw [← nhdsLT_sup_nhdsGE, eventually_sup]
  constructor
  · have h : ContinuousWithinAt (fun q ↦ q - c) (Iio p) p := by fun_prop
    exact (h.tendsto.mul (D.tendsto_probAtLeast_nhdsLT p)).eventually (gt_mem_nhds hb)
  · -- From the right, freeze demand at its higher value at the candidate price.
    have h : ContinuousAt (fun q ↦ (q - c) * D.probAtLeast p) p := by fun_prop
    filter_upwards [self_mem_nhdsWithin, h.continuousWithinAt (gt_mem_nhds hb)] with q hq hqb
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (D.antitone_probAtLeast hq)
      (sub_nonneg.mpr (le_trans (hs hp) hq))) hqb

/-- Any nonempty closed menu of prices with an upper bound admits an optimal posted
price, even with atoms or unbounded values. The menu need not be bounded below:
prices below continuation are dominated by any feasible nonnegative margin, or
by the greatest feasible price if all margins are negative. -/
theorem exists_isMaxOn_sellerProfit_postedPriceProblem_of_bddAbove
    (D : ValueDistribution) (lowestType highestType continuationValue acquisitionCost : ℝ)
    {prices : Set ℝ} (hne : prices.Nonempty) (hclosed : IsClosed prices)
    (hbdd : BddAbove prices) :
    ∃ p ∈ prices, IsMaxOn
      (fun q ↦ D.sellerProfit (postedPriceProblem lowestType highestType q)
        continuationValue acquisitionCost) prices p := by
  simp only [isMaxOn_iff, sellerProfit_postedPriceProblem, add_le_add_iff_left]
  by_cases h : (prices ∩ Ici continuationValue).Nonempty
  · obtain ⟨u, hu⟩ := hbdd
    have hc : IsCompact (prices ∩ Ici continuationValue) :=
      (isCompact_Icc (a := continuationValue) (b := u)).of_isClosed_subset
        (hclosed.inter isClosed_Ici) (fun _ hp ↦ ⟨hp.2, hu hp.1⟩)
    obtain ⟨p, hp, hmax⟩ :=
      (D.upperSemicontinuousOn_margin_mul_probAtLeast continuationValue
        inter_subset_right).exists_isMaxOn h hc
    refine ⟨p, hp.1, fun q hq ↦ ?_⟩
    rcases le_total continuationValue q with hq' | hq'
    · exact isMaxOn_iff.mp hmax q ⟨hq, hq'⟩
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq')
        (D.probAtLeast_nonneg q)).trans
        (mul_nonneg (sub_nonneg.mpr hp.2) (D.probAtLeast_nonneg p))
  · -- With negative margins a higher price both narrows the loss and reduces demand.
    have hg := hclosed.isGreatest_csSup hne hbdd
    have hneg : sSup prices ≤ continuationValue :=
      le_of_not_ge fun hle ↦ h ⟨_, hg.1, hle⟩
    refine ⟨_, hg.1, fun q hq ↦ ?_⟩
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_right (hg.2 hq) _)
      (D.probAtLeast_nonneg q)).trans
      (mul_le_mul_of_nonpos_left (D.antitone_probAtLeast (hg.2 hq)) (sub_nonpos.mpr hneg))

private theorem tendsto_margin_mul_probAtLeast_atTop (D : ValueDistribution) (c : ℝ)
    (hint : IntegrableOn (fun v : ℝ ↦ v) (Ici c) (D : Measure ℝ)) :
    Tendsto (fun p ↦ (p - c) * D.probAtLeast p) atTop (𝓝 0) := by
  have hi : IntegrableOn (fun v ↦ v - c) (Ici c) (D : Measure ℝ) :=
    hint.sub (integrableOn_const (measure_ne_top _ _))
  have ht := tendsto_setIntegral_of_antitone (s := Ici) (fun _ ↦ measurableSet_Ici)
    antitone_Ici ⟨c, hi⟩
  have hempty : (⋂ p : ℝ, Ici p) = ∅ := by
    simp [eq_empty_iff_forall_notMem, exists_gt]
  rw [hempty, setIntegral_empty] at ht
  -- The gain is bounded by all the surplus on the sale event.
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [eventually_ge_atTop c] with p hp
    exact mul_nonneg (sub_nonneg.mpr hp) (D.probAtLeast_nonneg p)
  · filter_upwards [eventually_ge_atTop c] with p hp
    rw [probAtLeast, ← D.measureReal_eq_coe_coeFn, mul_comm, ← smul_eq_mul,
      ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
      (hi.mono_set (Ici_subset_Ici.mpr hp)) measurableSet_Ici
      (fun _ hv ↦ sub_le_sub_right hv _)

/-- A nonempty closed price menu admits a profit maximizer when the expected gain
over continuation tends to zero at high prices. This requires no moment assumption
on the value distribution. -/
theorem exists_isMaxOn_sellerProfit_postedPriceProblem_of_tendsto
    (D : ValueDistribution) (lowestType highestType continuationValue acquisitionCost : ℝ)
    {prices : Set ℝ} (hne : prices.Nonempty) (hclosed : IsClosed prices)
    (ht : Tendsto (fun p ↦ (p - continuationValue) * D.probAtLeast p) atTop (𝓝 0)) :
    ∃ p ∈ prices, IsMaxOn
      (fun q ↦ D.sellerProfit (postedPriceProblem lowestType highestType q)
        continuationValue acquisitionCost) prices p := by
  by_cases hbdd : BddAbove prices
  · exact D.exists_isMaxOn_sellerProfit_postedPriceProblem_of_bddAbove
      lowestType highestType continuationValue acquisitionCost hne hclosed hbdd
  simp only [isMaxOn_iff, sellerProfit_postedPriceProblem, add_le_add_iff_left]
  by_cases h : ∃ p ∈ prices, 0 < (p - continuationValue) * D.probAtLeast p
  · obtain ⟨p, hp, hpos⟩ := h
    obtain ⟨u, hu⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hpos))
    have hpu : p ∈ prices ∩ Iic (max p u) := ⟨hp, le_max_left p u⟩
    obtain ⟨r, hr, hmax⟩ := D.exists_isMaxOn_sellerProfit_postedPriceProblem_of_bddAbove
      lowestType highestType continuationValue acquisitionCost ⟨p, hpu⟩
        (hclosed.inter isClosed_Iic) (bddAbove_Iic.mono inter_subset_right)
    simp only [isMaxOn_iff, sellerProfit_postedPriceProblem, add_le_add_iff_left] at hmax
    refine ⟨r, hr.1, fun q hq ↦ ?_⟩
    rcases le_total q (max p u) with hqu | hqu
    · exact hmax q ⟨hq, hqu⟩
    · exact (hu q ((le_max_right _ _).trans hqu)).le.trans (hmax p hpu)
  · obtain ⟨p, hp, hpc⟩ := not_bddAbove_iff.mp hbdd continuationValue
    refine ⟨p, hp, fun q hq ↦ ?_⟩
    exact (le_of_not_gt fun hq' ↦ h ⟨q, hq, hq'⟩).trans
      (mul_nonneg (sub_nonneg.mpr hpc.le) (D.probAtLeast_nonneg p))

/-- A nonempty closed price menu admits a profit maximizer if values are integrable
above continuation. Neither a price cap nor a moment condition on the lower tail
is required. At high prices profit tends to continuation minus acquisition cost. -/
theorem exists_isMaxOn_sellerProfit_postedPriceProblem_of_integrableOn
    (D : ValueDistribution) (lowestType highestType continuationValue acquisitionCost : ℝ)
    {prices : Set ℝ} (hne : prices.Nonempty) (hclosed : IsClosed prices)
    (hint : IntegrableOn (fun v : ℝ ↦ v) (Ici continuationValue) (D : Measure ℝ)) :
    ∃ p ∈ prices, IsMaxOn
      (fun q ↦ D.sellerProfit (postedPriceProblem lowestType highestType q)
        continuationValue acquisitionCost) prices p :=
  D.exists_isMaxOn_sellerProfit_postedPriceProblem_of_tendsto
    lowestType highestType continuationValue acquisitionCost hne hclosed
    (D.tendsto_margin_mul_probAtLeast_atTop continuationValue hint)

end ValueDistribution

end

end MathEconLib
