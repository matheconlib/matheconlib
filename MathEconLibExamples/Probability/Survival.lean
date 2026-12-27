/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# A bounded contract with no common pricing law

On the sample space `ℕ` the draw `ω` is the last date of survival. At date `t` one
observes `min t ω`. As long as the contract survives, its discounted price is
`1 / (1 + P[ω ≥ t])`. After default it is zero.

Fix a full-support probability `P`. For any finite horizon `N`, the equal mixture of `P`
and a point mass at `N` is an equivalent martingale probability up to `N`. In particular,
one law works for all trades through the chosen horizon. Yet no probability works at
every date. Prices start at one half, stay between zero and one and tend to zero on every
path. Dominated convergence contradicts constancy of the mean.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace MathEconLib.Examples.Survival

/-- All states that have survived so far are indistinguishable. -/
def history : Filtration ℕ (inferInstance : MeasurableSpace ℕ) where
  seq t := MeasurableSpace.comap (fun ω ↦ min t ω) inferInstance
  mono' := by
    rintro s t h A ⟨B, _, rfl⟩
    refine ⟨(fun i ↦ min s i) ⁻¹' B, Set.to_countable _ |>.measurableSet, ?_⟩
    ext ω
    simp [← min_assoc, min_eq_left h]
  le' t := (measurable_of_countable (fun ω ↦ min t ω)).comap_le

/-- The value if the contract is still alive, or zero after default. -/
noncomputable def price (P : Measure ℕ) (t : ℕ) : ℕ → ℝ :=
  (Set.Ici t).indicator fun _ ↦ (1 + P.real (Set.Ici t))⁻¹

variable (P : Measure ℕ)

theorem stronglyAdapted : StronglyAdapted history (price P) := by
  intro t
  refine stronglyMeasurable_const.indicator ?_
  refine ⟨{t}, measurableSet_singleton _, ?_⟩
  ext ω
  simp

theorem price_bound (t ω : ℕ) : ‖price P t ω‖ ≤ 1 := by
  by_cases ht : t ≤ ω
  · simp only [price, Set.indicator_of_mem (show ω ∈ Set.Ici t from ht), Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ (1 + P.real (Set.Ici t))⁻¹)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right measureReal_nonneg)
  · simp [price, ht]

private theorem integrable_price (Q : Measure ℕ) [IsFiniteMeasure Q] (t : ℕ) :
    Integrable (price P t) Q :=
  Integrable.of_bound ((stronglyAdapted P t).mono (history.le _)).aestronglyMeasurable 1
    (ae_of_all _ (price_bound P t))

/-- Split the mass equally between the initial law and a draw at the horizon. -/
noncomputable def horizonLaw (N : ℕ) : Measure ℕ :=
  (2 : ℝ≥0∞)⁻¹ • (P + Measure.dirac N)

variable [IsProbabilityMeasure P]

instance (N : ℕ) : IsProbabilityMeasure (horizonLaw P N) := by
  constructor
  rw [horizonLaw, smul_apply, smul_eq_mul, add_apply, measure_univ, measure_univ,
    one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by simp)]

omit [IsProbabilityMeasure P] in
theorem equivalent (hp : ∀ n, P {n} ≠ 0) (N : ℕ) :
    horizonLaw P N ≪ P ∧ P ≪ horizonLaw P N := by
  constructor
  · intro A hA
    have hn : N ∉ A := fun h ↦ hp N (measure_mono_null (Set.singleton_subset_iff.mpr h) hA)
    simp [horizonLaw, hA, Measure.dirac_apply' _ ((Set.to_countable A).measurableSet), hn]
  · exact (Measure.absolutelyContinuous_of_le (show P ≤ P + Measure.dirac N from
      le_add_of_nonneg_right bot_le)).trans
        (Measure.absolutelyContinuous_smul (by simp : (2 : ℝ≥0∞)⁻¹ ≠ 0))

private theorem mean_price {N t : ℕ} (h : t ≤ N) :
    (∫ ω, price P t ω ∂horizonLaw P N) = 1 / 2 := by
  have hm := (Set.to_countable (Set.Ici t)).measurableSet
  have hp : 0 < 1 + P.real (Set.Ici t) := by positivity
  rw [price, integral_indicator hm, setIntegral_const, smul_eq_mul]
  have he : (horizonLaw P N).real (Set.Ici t) = 2⁻¹ * (P.real (Set.Ici t) + 1) := by
    rw [measureReal_def, horizonLaw, smul_apply, smul_eq_mul, add_apply,
      Measure.dirac_apply' _ hm, Set.indicator_of_mem (show N ∈ Set.Ici t from h),
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_add (measure_ne_top _ _) (by simp)]
    simp [measureReal_def]
  rw [he, add_comm (P.real _)]
  field_simp

private theorem history_mem {s : ℕ} {A : Set ℕ} (hA : MeasurableSet[history s] A)
    {ω : ℕ} (hs : s ≤ ω) : ω ∈ A ↔ s ∈ A := by
  obtain ⟨B, _, rfl⟩ := hA
  simp [min_eq_left hs]

open scoped Classical in
private theorem mean_on_event {N s t : ℕ} (hst : s ≤ t) (ht : t ≤ N)
    {A : Set ℕ} (hA : MeasurableSet[history s] A) :
    (∫ ω in A, price P t ω ∂horizonLaw P N) = if s ∈ A then 1 / 2 else 0 := by
  classical
  rw [← integral_indicator (history.le _ _ hA)]
  split
  next hs =>
    have he : A.indicator (price P t) = price P t := by
      ext ω
      by_cases h : t ≤ ω
      · exact Set.indicator_of_mem ((history_mem hA (hst.trans h)).mpr hs) _
      · by_cases ha : ω ∈ A <;> simp [ha, price, h]
    rw [he, mean_price P ht]
  next hs =>
    have he : A.indicator (price P t) = 0 := by
      ext ω
      by_cases h : t ≤ ω
      · exact Set.indicator_of_notMem (mt (history_mem hA (hst.trans h)).mp hs) _
      · by_cases ha : ω ∈ A <;> simp [ha, price, h]
    rw [he]
    simp

/-- The same pricing law works simultaneously at all dates up to the horizon. -/
theorem martingale (N : ℕ) :
    Martingale (fun t ↦ price P (min t N)) history (horizonLaw P N) := by
  constructor
  · exact fun t ↦ (stronglyAdapted P _).mono (history.mono (min_le_left t N))
  intro s t hst
  refine (ae_eq_condExp_of_forall_setIntegral_eq (history.le s)
    (integrable_price P _ (min t N)) (fun _ _ _ ↦ (integrable_price P _ _).integrableOn)
    ?_ ((stronglyAdapted P _).mono (history.mono (min_le_left s N))).aestronglyMeasurable).symm
  intro A hA _
  rcases le_total N s with h | h
  · rw [min_eq_right h, min_eq_right (h.trans hst)]
  · rw [min_eq_left h, mean_on_event P le_rfl h hA, mean_on_event P (le_min hst h)
        (min_le_right _ _) hA]

/-- Despite finite-horizon pricing, no probability makes the whole process a martingale. -/
theorem no_common_law (Q : Measure ℕ) [IsProbabilityMeasure Q] :
    ¬Martingale (price P) history Q := by
  intro hM
  have hmean (t : ℕ) : (∫ ω, price P t ω ∂Q) = 1 / 2 := by
    have he := hM.setIntegral_eq (Nat.zero_le t) MeasurableSet.univ
    have h0 : price P 0 = fun _ ↦ 1 / 2 := by
      ext ω
      simp [price, measureReal_def, one_add_one_eq_two, one_div]
    simpa [h0] using he.symm
  have ht : Tendsto (fun t ↦ ∫ ω, price P t ω ∂Q) atTop (𝓝 (0 : ℝ)) := by
    have hz : (∫ _ω : ℕ, (0 : ℝ) ∂Q) = 0 := by simp
    rw [← hz]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun t ↦ (hM.integrable t).aestronglyMeasurable)
      (integrable_const _) (fun t ↦ ae_of_all _ (price_bound P t)) ?_
    refine ae_of_all _ fun ω ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ω] with t ht
    simp [price, ht.not_ge]
  simp_rw [hmean] at ht
  exact (by norm_num : (1 : ℝ) / 2 ≠ 0) (tendsto_nhds_unique tendsto_const_nhds ht)

/-- Treat every nonnegative real time as a possible trading date. The observation
changes only at integer dates. -/
noncomputable def clockHistory : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℕ) where
  seq t := history ⌊t⌋₊
  mono' _ _ h := history.mono (Nat.floor_mono h)
  le' _ := history.le _

/-- The piecewise constant discounted price on the nonnegative real line. -/
noncomputable def clockPrice (P : Measure ℕ) (t : ℝ≥0) := price P ⌊t⌋₊

/-- A single equivalent law works at every real trading time up to any given real
horizon. Positions need not be restricted to integer dates. -/
theorem exists_clock_law (hp : ∀ n, P {n} ≠ 0) (T : ℝ≥0) :
    ∃ Q : Measure ℕ, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      Martingale (fun t ↦ clockPrice P (min t T)) clockHistory Q := by
  let N := ⌊T⌋₊
  obtain ⟨hQP, hPQ⟩ := equivalent P hp N
  refine ⟨horizonLaw P N, inferInstance, hQP, hPQ, ?_⟩
  have he (t : ℝ≥0) : clockPrice P (min t T) = price P (min ⌊t⌋₊ N) := by
    unfold clockPrice N
    rw [Nat.floor_mono.map_min]
  simp_rw [he]
  exact ⟨fun t ↦ (martingale P N).1 ⌊t⌋₊,
    fun s t h ↦ (martingale P N).condExp_ae_eq (Nat.floor_mono h)⟩

/-- No law works for all nonnegative real dates, by restriction to integer dates. -/
theorem no_common_clock_law (Q : Measure ℕ) [IsProbabilityMeasure Q] :
    ¬Martingale (clockPrice P) clockHistory Q := by
  intro hM
  apply no_common_law P Q
  have he (t : ℕ) : clockHistory t = history t := by
    change history ⌊(t : ℝ≥0)⌋₊ = _
    rw [Nat.floor_natCast]
  constructor
  · exact stronglyAdapted P
  intro s t hst
  simpa [clockPrice, he] using hM.condExp_ae_eq (show (s : ℝ≥0) ≤ t by exact_mod_cast hst)

end MathEconLib.Examples.Survival
