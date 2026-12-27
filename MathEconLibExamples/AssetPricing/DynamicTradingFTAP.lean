/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

public import MathEconLib.ForMathlib.MeasureTheory.EquivalentMartingale
public import MathEconLib.ForMathlib.MeasureTheory.MartingaleRepresentation
public import MathEconLib.Probability.FinDist.Measure
public import MathEconLibExamples.AssetPricing.DynamicTrading

import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# The first and second FTAPs on the two-step walk

The signals of `DynamicTrading` are the information available just before each trade:
nothing at date zero, the first move at date one, and the full state at date two.
The finite no-arbitrage result supplies the hypothesis of the general-state theorem.
The uniform finite pricing law also gives a martingale after taking its associated measure.
Finite replication implies that this law is unique. Its four states attain the support bound.
-/

@[expose] public section

namespace MathEconLib.Examples.DynamicTradingFTAP

open MathEconLib.Probability MeasureTheory
open DynamicTrading
open scoped InnerProductSpace

local notation "State" => Bool × Bool

/-- The trader learns the first move at date one and the second at date two. -/
def information : Filtration ℕ (inferInstance : MeasurableSpace State) where
  seq t := if t = 0 then ⊥ else if t = 1 then
    (inferInstance : MeasurableSpace Bool).comap Prod.fst else inferInstance
  mono' := by
    intro s t hst
    by_cases hs : s = 0
    · simp [hs]
    by_cases ht : t = 1
    · have hs' : s = 1 := by omega
      simp [hs', ht]
    · have ht' : t ≠ 0 := by omega
      by_cases hs' : s = 1
      · simpa [hs, hs', ht, ht'] using measurable_fst.comap_le
      · simp [hs, hs', ht, ht']
  le' t := by
    split_ifs <;> first | exact bot_le | exact measurable_fst.comap_le | exact le_rfl

private theorem information_zero :
    information 0 = (inferInstance : MeasurableSpace Bool).comap (history false) := by
  change (⊥ : MeasurableSpace State) = (inferInstance : MeasurableSpace Bool).comap (history false)
  rw [show history false = (fun _ ↦ false) from rfl, MeasurableSpace.comap_const]

private theorem information_one :
    information 1 = (inferInstance : MeasurableSpace Bool).comap (history true) := rfl

/-- Discounted prices start at three, move by the two increments, and then stay fixed. -/
noncomputable def price (t : ℕ) (ω : State) : ℝ :=
  if t = 0 then 3 else if t = 1 then 3 + step false ω else 3 + step false ω + step true ω

private theorem price_adapted (t : ℕ) : StronglyMeasurable[information t] (price t) := by
  by_cases ht₀ : t = 0
  · subst t
    exact stronglyMeasurable_const
  by_cases ht₁ : t = 1
  · subst t
    rw [information_one]
    have hm : Measurable (fun a : Bool ↦ (3 : ℝ) + if a then 1 else -1) :=
      measurable_of_countable _
    exact (hm.comp (comap_measurable (history true))).stronglyMeasurable
  · change StronglyMeasurable[if t = 0 then ⊥ else if t = 1 then
      (inferInstance : MeasurableSpace Bool).comap Prod.fst else inferInstance] (price t)
    rw [ite_eq_right ht₀, ite_eq_right ht₁]
    exact (measurable_of_countable (price t)).stronglyMeasurable

private theorem first_increment (ω : State) : price 1 ω - price 0 ω = step false ω := by
  simp [price]

private theorem second_increment (ω : State) : price 2 ω - price 1 ω = step true ω := by
  simp [price]

/-- The equally weighted law on the four states. -/
noncomputable abbrev law : Measure State := (FinDist.uniform (α := State)).toMeasure

private theorem law_singleton_ne_zero (ω : State) : law {ω} ≠ 0 := by
  change (FinDist.uniform (α := State)).toPMF.toMeasure {ω} ≠ 0
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω)]
  change ENNReal.ofReal (FinDist.uniform.pmf ω) ≠ 0
  exact (ENNReal.ofReal_pos.mpr (by rw [FinDist.uniform_pmf]; norm_num [Fintype.card_prod])).ne'

/-- Apply the general-state first FTAP to the no-arbitrage result on the finite walk. -/
theorem exists_equivalent_martingale_law :
    ∃ Q : Measure State, IsProbabilityMeasure Q ∧ Q ≪ law ∧ law ≪ Q ∧
    Martingale (fun t ↦ price (min t 2)) information Q := by
  apply (exists_equivalent_martingale_iff (fun t _ ↦ price_adapted t)).2
  intro h hh hn
  have h₀ := hh 0 (by decide)
  have h₁ := hh 1 (by decide)
  rw [information_zero] at h₀
  rw [information_one] at h₁
  obtain ⟨z₀, _, hz₀⟩ := h₀.exists_eq_measurable_comp
  obtain ⟨z₁, _, hz₁⟩ := h₁.exists_eq_measurable_comp
  let z (i : Bool) := if i then z₁ else z₀
  have hgain :
      (fun ω ↦ ∑ t ∈ Finset.range 2, ⟪h t ω, price (t + 1) ω - price t ω⟫_ℝ) =
        gains history step z := by
    funext ω
    simp [Finset.sum_range_succ, first_increment, second_increment, gains, hz₀, hz₁, z,
      mul_comm, add_comm]
  rw [hgain] at hn ⊢
  have hz := noArbitrage_tree z (fun ω ↦ ae_iff_of_countable.mp hn ω (law_singleton_ne_zero ω))
  rw [hz]

/-- The finite law with zero instrument moments makes the price process a martingale. -/
private theorem martingale_of_fair (d : FinDist State)
    (hfair : ∀ i (z : Bool → ℝ), d.expect (fun ω ↦ z (history i ω) * step i ω) = 0) :
    Martingale price information d.toMeasure := by
  refine martingale_of_setIntegral_eq_succ price_adapted (fun t ↦ d.integrable_toMeasure (price t))
    fun t A hA ↦ ?_
  have hperiod (i : Bool) (ht : information t = (inferInstance : MeasurableSpace Bool).comap
      (history i)) (hd : ∀ ω, price (t + 1) ω - price t ω = step i ω) :
      ∫ ω in A, price t ω ∂d.toMeasure = ∫ ω in A, price (t + 1) ω ∂d.toMeasure := by
    rw [ht] at hA
    obtain ⟨B, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
    have h := hfair i (B.indicator fun _ ↦ 1)
    rw [FinDist.expect_eq_integral] at h
    have he : (fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (history i ω) * step i ω) =
        (history i ⁻¹' B).indicator (fun ω ↦ price (t + 1) ω - price t ω) := by
      funext ω
      by_cases hω : history i ω ∈ B <;> simp [hω, hd]
    rw [he, integral_indicator MeasurableSet.of_discrete,
      integral_sub (d.integrable_toMeasure _).integrableOn
        (d.integrable_toMeasure _).integrableOn] at h
    exact (sub_eq_zero.mp h).symm
  by_cases ht₀ : t = 0
  · subst t
    exact hperiod false information_zero first_increment
  by_cases ht₁ : t = 1
  · subst t
    exact hperiod true information_one second_increment
  simp [price, ht₀, ht₁]

/-- The same uniform law used in the finite FTAP prices the walk at both dates. -/
theorem martingale_uniform : Martingale price information law := martingale_of_fair _ fair_uniform

private theorem price_min_two (t : ℕ) : price (min t 2) = price t := by
  rcases le_or_gt t 2 with ht | ht
  · rw [min_eq_left ht]
  · funext ω
    have h₀ : t ≠ 0 := by omega
    have h₁ : t ≠ 1 := by omega
    simp [price, min_eq_right ht.le, h₀, h₁]

/-- The finite tree's replicating strategies imply uniqueness of its martingale law. -/
theorem unique_martingale_law :
    ∃! Q : Measure State, IsProbabilityMeasure Q ∧ Q ≪ law ∧ law ≪ Q ∧
      Martingale (fun t ↦ price (min t 2)) information Q := by
  have hm : Martingale (fun t ↦ price (min t 2)) information law := by
    simpa only [price_min_two] using martingale_uniform
  apply (existsUnique_equivalent_martingale_iff
    ⟨law, inferInstance, Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl, hm⟩).2
  intro y _
  obtain ⟨⟨a, z⟩, hz⟩ := replicate_tree y
  let h (t : ℕ) (ω : State) : ℝ :=
    if t = 0 then z false (history false ω) else z true (history true ω)
  refine ⟨a, h, ?_, ae_of_all _ fun ω ↦ ?_⟩
  · intro t ht
    have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl | rfl
    · rw [information_zero]
      exact ((measurable_of_countable (z false)).comp
        (comap_measurable (history false))).stronglyMeasurable
    · rw [information_one]
      exact ((measurable_of_countable (z true)).comp
        (comap_measurable (history true))).stronglyMeasurable
  · have hω := congrFun hz ω
    change a + gains history step z ω = y ω at hω
    simpa [h, Finset.sum_range_succ, first_increment, second_increment, gains, mul_comm, add_comm]
      using hω.symm

/-- The two-step walk attains the support bound `(1 + 1)^2` for one traded risk. -/
theorem support_bound_attained : (law.map (id : State → State)).support.encard = 4 := by
  have hle : (law.map (id : State → State)).support.encard ≤ 4 := by
    simpa using encard_support_map_le_of_existsUnique_equivalent_martingale
      unique_martingale_law (measurable_id : Measurable (id : State → State))
  refine le_antisymm hle ?_
  have hs : law.support = Set.univ := Set.eq_univ_of_forall fun ω ↦ by
    apply (Measure.mem_support_iff_forall ω).2
    intro U hU
    exact (pos_iff_ne_zero.mpr (law_singleton_ne_zero ω)).trans_le
      (measure_mono (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
  rw [Measure.map_id, hs, Set.encard_univ]
  norm_num [Fintype.card_prod]

end MathEconLib.Examples.DynamicTradingFTAP
