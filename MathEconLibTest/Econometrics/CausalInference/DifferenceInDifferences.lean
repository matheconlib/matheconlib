/-
Copyright (c) 2027 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

import MathEconLib.Econometrics.CausalInference.DifferenceInDifferences
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Difference in differences: applications and boundary cases

An already-treated comparison group, nuisance components beyond two-way ones, and repeated
cross-sections sampled from one population.
-/

set_option linter.privateModule false

open MeasureTheory ProbabilityTheory MathEconLib.CausalInference MathEconLib.Statistics

namespace DifferenceInDifferencesTest

/-- Two units and two dates. The treated unit `true` has effect 3 at follow-up. The comparison unit
`false` is treated at both dates, with a constant effect 5. Untreated outcomes rise by 1. -/
def response (s : Bool) : PotentialResponse (Option Bool) Bool ℝ := fun r _ ↦
  (if s then 1 else 0) + match r with
    | none => 0
    | some true => if s then 3 else 0
    | some false => 5

/-- The already-treated comparison recovers the effect, because its own effect does not change. -/
example : ∫ i, ((response true).select some i - (response false).select some i)
      ∂Measure.dirac true -
    ∫ i, ((response true).select some i - (response false).select some i) ∂Measure.dirac false =
      3 := by
  rw [DifferenceInDifferences.did_eq_att (Y := response) (G := some) (H := fun _ ↦ none)
    (obs := fun s ↦ (response s).select some) (b := false) (t := true) .rfl .rfl .of_finite
    .of_finite .of_finite .of_finite]
  all_goals norm_num [integral_dirac, response, PotentialResponse.effect, PotentialResponse.select]

section Means

variable {Ω R T E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : T → PotentialResponse R Ω E} {G H : Ω → R} {obs : T → Ω → E} {b t : T} {ν κ : Measure Ω}

/-- A common effect `τ` of the target group is recovered under a probability law when the outcome
space is complete. -/
theorem did_eq_const [CompleteSpace E] [IsProbabilityMeasure ν] {τ : E}
    (consistent_base : obs b =ᵐ[ν + κ] (Y b).select G)
    (consistent_post : obs t =ᵐ[ν + κ] (Y t).select G)
    (reference : Integrable (fun i ↦ (Y t).select H i - (Y b).select H i) (ν + κ))
    (effect_base : (Y b).effect G H =ᵐ[ν] 0) (effect_post : (Y t).effect G H =ᵐ[ν] fun _ ↦ τ)
    (effect_comparison : (fun i ↦ (Y t).effect G H i - (Y b).effect G H i) =ᵐ[κ] 0)
    (parallel : ∫ i, ((Y t).select H i - (Y b).select H i) ∂ν =
      ∫ i, ((Y t).select H i - (Y b).select H i) ∂κ) :
    ∫ i, (obs t i - obs b i) ∂ν - ∫ i, (obs t i - obs b i) ∂κ = τ := by
  rw [DifferenceInDifferences.did_eq_att consistent_base consistent_post reference
    ((integrable_zero _ _ _).congr effect_base.symm)
    ((integrable_const τ).congr effect_post.symm)
    ((integrable_zero _ _ _).congr effect_comparison.symm) parallel
    (by simp [integral_congr_ae effect_base]) (by simp [integral_congr_ae effect_comparison]),
    integral_congr_ae effect_post]
  simp

/-- Without completeness, every integral is zero by convention, so the identities hold but the
integral of a constant effect is not the effect. -/
example (hE : ¬ CompleteSpace E) (τ : E) : ∫ _, τ ∂ν = 0 := integral_of_not_completeSpace hE

end Means

/-- Positive mass is needed in `did_cond_eq_att`. Nobody is ever treated, untreated outcomes rise by
1, and the target group is null. Every other assumption holds with `δ = 1`, but the contrast is `-1`
and the effect is zero. -/
example : let μ : Measure Bool := Measure.dirac false
    let Y : Bool → PotentialResponse Unit Bool ℝ := fun s _ _ ↦ if s then 1 else 0
    ∫ i, ((Y true).select (fun _ ↦ ()) i - (Y false).select (fun _ ↦ ()) i) ∂μ.restrict {true} =
        μ.real {true} • 1 ∧
      ∫ i, ((Y true).select (fun _ ↦ ()) i - (Y false).select (fun _ ↦ ()) i) ∂μ.restrict {false} =
        μ.real {false} • 1 ∧
      ∫ i, ((Y true).select (fun _ ↦ ()) i - (Y false).select (fun _ ↦ ()) i) ∂μ[|{true}] -
        ∫ i, ((Y true).select (fun _ ↦ ()) i - (Y false).select (fun _ ↦ ()) i) ∂μ[|{false}] = -1 ∧
      ∫ i, (Y true).effect (fun _ ↦ ()) (fun _ ↦ ()) i ∂μ[|{true}] = 0 := by
  simp [PotentialResponse.select, PotentialResponse.effect, ProbabilityTheory.cond, Measure.real]

/-- A before-after comparison of one group is not a two-way contrast, so parallel trends alone does
not remove the common change. -/
example : ¬ IsTwoWayContrast fun (_ : Unit) (t : Bool) ↦ if t then (1 : ℝ) else -1 := fun h ↦ by
  simpa using h.sum_group true

/-- Group-specific linear trends. Weights that also sum to zero against the date within each group
remove them, by the same lemma with a larger space of components. -/
theorem linearTrends {J : Type*} [Fintype J] {n : ℕ} {a : J → Fin n → ℝ} (ha : IsTwoWayContrast a)
    (hl : ∀ j, ∑ t, a j t * (t : ℝ) = 0) {m e : J → Fin n → ℝ} {u γ : J → ℝ} {v : Fin n → ℝ}
    (trend : ∀ j t, a j t ≠ 0 → m j t = u j + v t + γ j * t + e j t) :
    ∑ j, ∑ t, a j t * m j t = ∑ j, ∑ t, a j t * e j t := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine sum_smul_eq_of_eq_zero (a := fun c : J × Fin n ↦ a c.1 c.2)
    (u := fun c ↦ u c.1 + v c.2 + γ c.1 * c.2) ?_ fun c ↦ trend c.1 c.2
  have h := ha.sum_smul_add_eq_zero u v
  simp only [smul_eq_mul, mul_add, Fintype.sum_prod_type, Finset.sum_add_distrib] at h ⊢
  rw [h, zero_add]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← mul_zero (γ j), ← hl j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by ring

/-- Triple differences. The product of contrasts across subgroups, groups, and dates removes every
component that omits at least one of the three. -/
theorem tripleDifference {S J T : Type*} [Fintype S] [Fintype J] [Fintype T] {k : S → ℝ} {p : J → ℝ}
    {q : T → ℝ} (hk : ∑ s, k s = 0) (hp : ∑ j, p j = 0) (hq : ∑ t, q t = 0) {m e : S → J → T → ℝ}
    {α : S → J → ℝ} {β : S → T → ℝ} {γ : J → T → ℝ}
    (trend : ∀ s j t, m s j t = α s j + β s t + γ j t + e s j t) :
    ∑ s, ∑ j, ∑ t, k s * p j * q t * m s j t = ∑ s, ∑ j, ∑ t, k s * p j * q t * e s j t := by
  have h1 : ∑ s, ∑ j, ∑ t, k s * p j * q t * α s j = 0 := by
    simp only [mul_right_comm _ (q _), ← Finset.mul_sum, hq, mul_zero, Finset.sum_const_zero]
  have h2 : ∑ s, ∑ j, ∑ t, k s * p j * q t * β s t = 0 := by
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [← zero_mul (k s * q t * β s t), ← hp, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h3 : ∑ s, ∑ j, ∑ t, k s * p j * q t * γ j t = 0 := by
    rw [← zero_mul (∑ j, ∑ t, p j * q t * γ j t), ← hk, Finset.sum_mul]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun t _ ↦ by ring
  simp only [trend, mul_add, Finset.sum_add_distrib, h1, h2, h3, zero_add]

/-- Pooled cross-sections. If sampling dates are independent of characteristics, each date's group
mean of any function of the characteristics is the group mean in the population. -/
theorem integral_cond_date {Ω Z S E : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [MeasurableSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω}
    [IsFiniteMeasure μ] {z : Ω → Z} {s : Ω → S} (hz : Measurable z) (hs : Measurable s)
    (h : IndepFun z s μ) {A : Set Z} (hA : MeasurableSet A) {B : Set S} (hB : MeasurableSet B)
    (hpos : μ (s ⁻¹' B) ≠ 0) {f : Z → E} (hf : StronglyMeasurable f) :
    ∫ i, f (z i) ∂μ[|z ⁻¹' A ∩ s ⁻¹' B] = ∫ i, f (z i) ∂μ[|z ⁻¹' A] := by
  rw [← integral_map hz.aemeasurable hf.aestronglyMeasurable,
    DifferenceInDifferences.map_cond_inter_of_indepFun hz hs h hA hB hpos,
    integral_map hz.aemeasurable hf.aestronglyMeasurable]

end DifferenceInDifferencesTest
