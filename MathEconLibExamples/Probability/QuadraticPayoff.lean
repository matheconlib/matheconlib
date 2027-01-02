/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module


public import MathEconLib.ForMathlib.MeasureTheory.MartingaleRepresentation
public import MathEconLib.ForMathlib.MeasureTheory.PredictableGains
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Tactic.Ring

/-!
# A quadratic payoff in a one-period market

The discounted gain on one contract is a real draw observed at maturity. A cash position
pays one unit for each unit invested. The price process of the contract starts at zero.
We compare two specifications of the law of the draw.

* Under a centered law concentrated on `{-1, 1}`, a constant position and cash suffice to
  replicate every claim. The equivalent martingale probability is unique.
* Under a standard normal law, the values of the squared gain under equivalent martingale
  probabilities with a finite second moment form the entire open positive half-line.
  A family of centered Gaussian laws attains every such value. The square has no
  replicating strategy, even if positions are allowed to be unbounded. The support bound
  rules out uniqueness under this law for any finite-dimensional market at finite horizon.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal InnerProductSpace

namespace MathEconLib.Examples.QuadraticPayoff

/-- The draw becomes observable after the trading decision. -/
def information : Filtration ℕ (inferInstance : MeasurableSpace ℝ) where
  seq t := if t = 0 then ⊥ else inferInstance
  mono' := by
    intro i j hij
    by_cases h : i = 0
    · simp [h]
    · have hj : j ≠ 0 := by omega
      simp [h, hj]
  le' t := by split <;> simp

/-- Accumulated gain from the contract. -/
noncomputable def price (t : ℕ) (x : ℝ) := if t = 0 then 0 else x

private theorem price_succ (n : ℕ) : price (min (n + 1) 1) = id := by
  rw [min_eq_right (Nat.succ_le_succ (Nat.zero_le _))]
  rfl

/-- The gain process is a martingale under any integrable centered law. -/
theorem martingale {P : Measure ℝ} [IsProbabilityMeasure P] (hi : Integrable id P)
    (he : (∫ x, x ∂P) = 0) : Martingale (fun t ↦ price (min t 1)) information P := by
  constructor
  · intro t
    cases t with
    | zero => exact stronglyMeasurable_const
    | succ t =>
      simp only [price_succ]
      change StronglyMeasurable (id : ℝ → ℝ)
      exact stronglyMeasurable_id
  · intro s t h
    cases t with
    | zero =>
      obtain rfl := Nat.eq_zero_of_le_zero h
      exact Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (information.le 0)
        (stronglyMeasurable_const (b := (0 : ℝ))) (integrable_const _))
    | succ t =>
      simp only [price_succ]
      cases s with
      | zero =>
        change P[id | ⊥] =ᵐ[P] fun _ ↦ (0 : ℝ)
        rw [condExp_bot]
        simp [he]
      | succ s =>
        simp only [price_succ]
        exact Filter.EventuallyEq.of_eq
          (condExp_of_stronglyMeasurable (information.le (s + 1))
            (show StronglyMeasurable (id : ℝ → ℝ) from stronglyMeasurable_id) hi)

/-- Two possible signs and no additional information give a complete market. -/
theorem unique_of_two_signs {P : Measure ℝ} [IsProbabilityMeasure P] (hi : Integrable id P)
    (he : (∫ x, x ∂P) = 0) (hs : ∀ᵐ x ∂P, x = -1 ∨ x = 1) :
    ∃! Q : Measure ℝ, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      Martingale (fun t ↦ price (min t 1)) information Q := by
  apply (existsUnique_equivalent_martingale_iff
    ⟨P, inferInstance, Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl,
      martingale hi he⟩).2
  intro y _
  refine ⟨(y 1 + y (-1)) / 2, fun _ _ ↦ (y 1 - y (-1)) / 2,
    fun _ _ ↦ stronglyMeasurable_const, ?_⟩
  filter_upwards [hs] with x hx
  rcases hx with rfl | rfl <;> simp [price] <;> ring

/-- A fair draw of the two signs gives a unique equivalent martingale law. -/
theorem unique_fair_draw :
    let P := bernoulliMeasure (-1 : ℝ) 1 ⟨1 / 2, by constructor <;> norm_num⟩
    ∃! Q : Measure ℝ, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      Martingale (fun t ↦ price (min t 1)) information Q := by
  intro P
  apply unique_of_two_signs (integrable_bernoulliMeasure _ _ _ id)
  · rw [show (fun x : ℝ ↦ x) = id from rfl, integral_bernoulliMeasure]
    norm_num
  · rw [bernoulliMeasure_def, ae_add_measure_iff]
    constructor <;> apply Measure.ae_smul_measure <;> simp

/-- All centered Gaussian laws of positive variance are equivalent to the reference law
and satisfy the required martingale identities. -/
theorem gaussian_martingale (v : ℝ≥0) (hv : v ≠ 0) :
    gaussianReal 0 v ≪ gaussianReal 0 1 ∧ gaussianReal 0 1 ≪ gaussianReal 0 v ∧
      Martingale (fun t ↦ price (min t 1)) information (gaussianReal 0 v) := by
  refine ⟨(gaussianReal_absolutelyContinuous _ hv).trans
      (gaussianReal_absolutelyContinuous' _ one_ne_zero),
    (gaussianReal_absolutelyContinuous _ one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' _ hv), martingale ?_ integral_id_gaussianReal⟩
  exact (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl

private theorem value_square (v : ℝ≥0) : (∫ x, x ^ 2 ∂gaussianReal 0 v) = (v : ℝ) := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa using h

/-- With a standard normal reference draw, precisely the strictly positive real numbers
occur as values of the square under equivalent martingale laws with finite second moment. -/
theorem exists_value_square_iff (c : ℝ) :
    (∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧ Q ≪ gaussianReal 0 1 ∧ gaussianReal 0 1 ≪ Q ∧
      Martingale (fun t ↦ price (min t 1)) information Q ∧
      Integrable (fun x ↦ x ^ 2) Q ∧ (∫ x, x ^ 2 ∂Q) = c) ↔ 0 < c := by
  constructor
  · rintro ⟨Q, _, _, hPQ, _, hi, rfl⟩
    have hp : 0 ≤ᵐ[Q] (fun x : ℝ ↦ x ^ 2) := ae_of_all _ fun _ ↦ sq_nonneg _
    refine lt_of_le_of_ne (integral_nonneg_of_ae hp) fun h ↦ ?_
    have hz := hPQ.ae_eq ((integral_eq_zero_iff_of_nonneg_ae hp hi).mp h.symm)
    have h0 := integral_eq_zero_of_ae hz
    rw [value_square] at h0
    simp at h0
  · intro hc
    let v : ℝ≥0 := ⟨c, hc.le⟩
    have hv : 0 < v := hc
    obtain ⟨hQP, hPQ, hM⟩ := gaussian_martingale v hv.ne'
    refine ⟨gaussianReal 0 v, inferInstance, hQP, hPQ, hM, ?_, value_square v⟩
    exact (memLp_id_gaussianReal' 2 (by simp)).integrable_sq

/-- There is no predictable trading strategy, at any initial capital, that pays the
squared gain almost surely under the standard normal law. -/
theorem square_unattainable :
    ¬∃ (a : ℝ) (h : ℕ → ℝ → ℝ), (∀ t < 1, StronglyMeasurable[information t] (h t)) ∧
      (fun x : ℝ ↦ x ^ 2) =ᵐ[gaussianReal 0 1] fun x ↦ a +
        ∑ t ∈ Finset.range 1, ⟪h t x, price (t + 1) x - price t x⟫_ℝ := by
  rintro ⟨a, h, hh, he⟩
  obtain ⟨Q, hQ, hQP, _, hM, hi, hv⟩ :=
    (exists_value_square_iff (|a| + 1)).mpr (by positivity)
  have heq := hM.integral_eq_of_replication hh hi (hQP.ae_eq he)
  exact ((le_abs_self a).trans_lt (lt_add_one _)).ne (heq.symm.trans hv)

/-- The market has equivalent martingale laws but cannot have exactly one. -/
theorem not_unique :
    ¬∃! Q : Measure ℝ, IsProbabilityMeasure Q ∧ Q ≪ gaussianReal 0 1 ∧ gaussianReal 0 1 ≪ Q ∧
      Martingale (fun t ↦ price (min t 1)) information Q := by
  rintro hu
  obtain ⟨Q, hQ, hQP, hPQ, hM, _⟩ := (exists_value_square_iff 1).mpr one_pos
  have hr := (existsUnique_equivalent_martingale_iff ⟨Q, hQ, hQP, hPQ, hM⟩).mp hu
  exact square_unattainable (hr _ (measurable_id'.pow_const 2))

/-- Under a standard normal draw, no finite number of traded risks and trading dates can
produce a unique equivalent martingale law on the whole space. This holds for any
filtration and any price process, including ones with no martingale law at all. -/
theorem not_unique_finite_horizon {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (S : ℕ → ℝ → F) (𝓕 : Filtration ℕ (inferInstance : MeasurableSpace ℝ))
    (T : ℕ) :
    ¬∃! Q : Measure ℝ, IsProbabilityMeasure Q ∧ Q ≪ gaussianReal 0 1 ∧ gaussianReal 0 1 ≪ Q ∧
      Martingale (fun t ↦ S (min t T)) 𝓕 Q := by
  intro hu
  have hf := Set.finite_of_encard_le_coe
    (encard_support_map_le_of_existsUnique_equivalent_martingale hu measurable_id)
  rw [Measure.map_id] at hf
  have hz := gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero
    (hf.countable.measure_zero volume)
  have ho := (mem_ae_iff_prob_eq_one hf.measurableSet).mp Measure.support_mem_ae
  exact zero_ne_one (hz.symm.trans ho)

end MathEconLib.Examples.QuadraticPayoff
