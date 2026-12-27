/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import Mathlib.Probability.Martingale.OptionalSampling
public import Mathlib.Probability.Process.LocalProperty
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Stopping a right-continuous martingale

Approximate a bounded stopping time from above by finite-valued stopping times from
a dense sequence. Conditional expectations of the same terminal value are uniformly
integrable. Thus countable-range optional sampling passes to the limit in `L¹` even if
the running maximum has no integrable envelope.
-/

open Filter Set TopologicalSpace
open scoped Topology

namespace MeasureTheory

variable {Ω ι : Type*} {m : MeasurableSpace Ω} [LinearOrder ι] [TopologicalSpace ι]
    [OrderTopology ι] [OrderBot ι] [SecondCountableTopology ι]
    {𝓕 : Filtration ι m} {τ : Ω → WithTop ι} {t : ι} {S : ι → Ω → ℝ}

namespace StoppingGrid

/-- Retain the earliest of the first `n` grid points after or at the stop, capped at `t`. -/
private noncomputable def grid (τ : Ω → WithTop ι) (t : ι) : ℕ → Ω → ι
  | 0 => fun _ ↦ t
  | n + 1 => fun ω ↦ if τ ω ≤ denseSeq ι n then min (denseSeq ι n) (grid τ t n ω)
      else grid τ t n ω

omit [OrderTopology ι] in
private lemma finite (τ : Ω → WithTop ι) (t : ι) (n : ℕ) : (range (grid τ t n)).Finite := by
  induction n with
  | zero => exact finite_range_const
  | succ n ih =>
    refine (ih.insert (denseSeq ι n)).subset ?_
    rintro _ ⟨ω, rfl⟩
    simp only [grid]
    split
    · rcases min_choice (denseSeq ι n) (grid τ t n ω) with h | h <;> rw [h]
      · exact mem_insert ..
      · exact mem_insert_of_mem _ (mem_range_self ω)
    · exact mem_insert_of_mem _ (mem_range_self ω)

omit [OrderTopology ι] in
private lemma bounds (h : ∀ ω, τ ω ≤ t) (ω : Ω) (n) :
    τ ω ≤ grid τ t n ω ∧ grid τ t n ω ≤ t := by
  induction n with
  | zero => exact ⟨h ω, le_rfl⟩
  | succ n ih =>
    simp only [grid]
    split
    next hn =>
      rw [WithTop.coe_min]
      exact ⟨le_min hn ih.1, (min_le_right ..).trans ih.2⟩
    next => exact ih

omit [OrderTopology ι] in
private lemma stopping (hτ : IsStoppingTime 𝓕 τ) (t : ι) (n) :
    IsStoppingTime 𝓕 (fun ω ↦ ↑(grid τ t n ω)) := by
  induction n with
  | zero => exact isStoppingTime_const _ _
  | succ n ih =>
    intro u
    by_cases h : denseSeq ι n ≤ u
    · have he : {ω | (↑(grid τ t (n + 1) ω) : WithTop ι) ≤ u} =
          {ω | τ ω ≤ denseSeq ι n} ∪ {ω | (↑(grid τ t n ω) : WithTop ι) ≤ u} := by
        ext ω
        by_cases hw : τ ω ≤ denseSeq ι n <;> simp [grid, hw, min_le_iff, h]
      rw [he]
      exact (𝓕.mono h _ (hτ _)).union (ih u)
    · have he : {ω | (↑(grid τ t (n + 1) ω) : WithTop ι) ≤ u} =
          {ω | (↑(grid τ t n ω) : WithTop ι) ≤ u} := by
        ext ω
        by_cases hw : τ ω ≤ denseSeq ι n <;> simp [grid, hw, min_le_iff, h]
      rw [he]
      exact ih u

private lemma converges [DenselyOrdered ι] (h : ∀ ω, τ ω ≤ t) (ω : Ω) :
    Tendsto (fun n ↦ grid τ t n ω) atTop (𝓝[≥] (τ ω).untopA) := by
  have hl (n) := WithTop.untopA_le (bounds h ω n).1
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_, ?_⟩,
    Eventually.of_forall fun n ↦ hl n⟩
  · exact fun a ha ↦ Eventually.of_forall fun n ↦ ha.trans_le (hl n)
  intro a ha
  have hd : Dense (range (denseSeq ι)) := denseRange_denseSeq ι
  obtain ⟨_, ⟨k, rfl⟩, hk, hka⟩ := hd.exists_between ha
  have hle : τ ω ≤ denseSeq ι k :=
    (WithTop.untopA_le_iff ((h ω).trans_lt (WithTop.coe_lt_top _)).ne).mp hk.le
  filter_upwards [eventually_ge_atTop (k + 1)] with n hn
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [grid, hle, ↓reduceIte]
    exact (min_le_left ..).trans_lt hka
  | succ n _ ih =>
    simp only [grid]
    split
    · exact (min_le_right ..).trans_lt ih
    · exact ih

omit [OrderTopology ι] in
private lemma finite_cast (τ : Ω → WithTop ι) (t : ι) (n) :
    (range (fun ω ↦ (↑(grid τ t n ω) : WithTop ι))).Countable := by
  exact ((finite τ t n).image (WithTop.some : ι → WithTop ι)).countable.mono
    (by rintro _ ⟨ω, rfl⟩; exact ⟨_, mem_range_self ω, rfl⟩)

omit [OrderTopology ι] in
private lemma measurable_grid (hS : StronglyAdapted 𝓕 S) (hτ : IsStoppingTime 𝓕 τ)
    (h : ∀ ω, τ ω ≤ t) (n) : Measurable[𝓕 t] fun ω ↦ S (grid τ t n ω) ω := by
  intro B hB
  have he : (fun ω ↦ S (grid τ t n ω) ω) ⁻¹' B =
      ⋃ i ∈ range (grid τ t n), {ω | ↑(grid τ t n ω) = (i : WithTop ι)} ∩ S i ⁻¹' B := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, WithTop.coe_eq_coe]
    exact ⟨fun hw ↦ ⟨_, mem_range_self ω, rfl, hw⟩, fun ⟨_, _, hi, h'⟩ ↦ hi.symm ▸ h'⟩
  rw [he]
  refine MeasurableSet.biUnion (finite τ t n).countable ?_
  rintro _ ⟨ω, rfl⟩
  apply 𝓕.mono (bounds h ω n).2
  exact ((stopping hτ t n).measurableSet_eq_of_countable_range
    (finite_cast τ t n) _).inter ((hS _).measurable hB)

end StoppingGrid

open StoppingGrid

variable [DenselyOrdered ι]

/-- For a real-valued adapted process with right-continuous paths, stopping at any
stopping time preserves adaptedness. -/
public lemma StronglyAdapted.stoppedProcess_of_rightContinuous (ha : StronglyAdapted 𝓕 S)
    (hc : ∀ ω s, ContinuousWithinAt (fun u ↦ S u ω) (Ici s) s)
    (hτ : IsStoppingTime 𝓕 τ) : StronglyAdapted 𝓕 (MeasureTheory.stoppedProcess S τ) := by
  intro t
  have hρ := (isStoppingTime_const 𝓕 t).min hτ
  have h (ω : Ω) : min (↑t) (τ ω) ≤ t := min_le_left _ _
  have hf : Measurable[𝓕 t] (MeasureTheory.stoppedProcess S τ t) := by
    let : MeasurableSpace Ω := 𝓕 t
    refine measurable_of_tendsto_metrizable (measurable_grid ha hρ h) ?_
    exact tendsto_pi_nhds.mpr fun ω ↦ (hc ω _).tendsto.comp (converges h ω)
  exact hf.stronglyMeasurable

variable {P : Measure Ω} [IsFiniteMeasure P]

/-- Bounded optional sampling for a right-continuous real martingale, expressed through
integrals on events known at the stopping time. The stopping time can have uncountable
range and the terminal value need only be integrable. -/
public theorem Martingale.integral_stoppedValue_of_rightContinuous (hm : Martingale S 𝓕 P)
    (hc : ∀ ω s, ContinuousWithinAt (fun u ↦ S u ω) (Ici s) s)
    (hτ : IsStoppingTime 𝓕 τ) (h : ∀ ω, τ ω ≤ t) :
    Integrable (stoppedValue S τ) P ∧ ∀ A, MeasurableSet[hτ.measurableSpace] A →
      ∫ ω in A, stoppedValue S τ ω ∂P = ∫ ω in A, S t ω ∂P := by
  let 𝒢 n := (stopping hτ t n).measurableSpace
  have hle (n) : 𝒢 n ≤ m := (stopping hτ t n).measurableSpace_le
  let Y n := P[S t | 𝒢 n]
  have he (n) : (fun ω ↦ S (grid τ t n ω) ω) =ᵐ[P] Y n := by
    have hb (ω) : (↑(grid τ t n ω) : WithTop ι) ≤ t :=
      WithTop.coe_le_coe.mpr (bounds h ω n).2
    filter_upwards [hm.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
      (stopping hτ t n) hb (finite_cast τ t n)] with ω hω
    simpa [stoppedValue] using hω
  have hl : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (stoppedValue S τ ω)) := by
    filter_upwards [ae_all_iff.mpr he] with ω hω
    exact ((hc ω (τ ω).untopA).tendsto.comp (converges h ω)).congr' (Eventually.of_forall hω)
  have hu : UniformIntegrable Y 1 P := (hm.integrable t).uniformIntegrable_condExp hle
  have hi := hu.integrable_of_ae_tendsto hl
  refine ⟨hi, fun A hA ↦ ?_⟩
  have ht := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun n ↦ (show Integrable (Y n) P from integrable_condExp).aestronglyMeasurable)
    (memLp_one_iff_integrable.mpr hi) hu.unifIntegrable hl
  have hg (n) : MeasurableSet[𝒢 n] A :=
    hτ.measurableSpace_mono (stopping hτ t n) (fun ω ↦ (bounds h ω n).1) A hA
  have hY (n) : ∫ ω in A, Y n ω ∂P = ∫ ω in A, S t ω ∂P :=
    setIntegral_condExp (hle n) (hm.integrable t) (hg n)
  exact tendsto_nhds_unique (tendsto_setIntegral_of_L1' _ (Eventually.of_forall
    fun _ ↦ integrable_condExp) ht A) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n ↦ (hY n).symm))

/-- Optional stopping on a densely ordered, second countable time axis. Neither the
stopping time nor the process is assumed bounded. -/
public theorem Martingale.stoppedProcess_of_rightContinuous (hm : Martingale S 𝓕 P)
    (hc : ∀ ω s, ContinuousWithinAt (fun u ↦ S u ω) (Ici s) s)
    (hτ : IsStoppingTime 𝓕 τ) : Martingale (MeasureTheory.stoppedProcess S τ) 𝓕 P := by
  have ha := hm.stronglyAdapted.stoppedProcess_of_rightContinuous hc hτ
  have hv (t) := hm.integral_stoppedValue_of_rightContinuous hc
    ((isStoppingTime_const 𝓕 t).min hτ) (t := t) (fun _ ↦ min_le_left _ _)
  have hi (u) : Integrable (MeasureTheory.stoppedProcess S τ u) P := (hv u).1
  refine ⟨ha, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) (hi t)
    (fun _ _ _ ↦ (hi s).integrableOn) ?_ (ha s).aestronglyMeasurable).symm
  intro A hA _
  let B := {ω | ↑s < τ ω}
  have hB : MeasurableSet[𝓕 s] B := hτ.measurableSet_gt _
  have he : (fun ω ↦ MeasureTheory.stoppedProcess S τ s ω -
      MeasureTheory.stoppedProcess S τ t ω) =
      B.indicator (fun ω ↦ S s ω - MeasureTheory.stoppedProcess S τ t ω) := by
    funext ω
    by_cases h : ω ∈ B
    · rw [indicator_of_mem h, stoppedProcess_eq_of_le
        (show (↑s : WithTop ι) ≤ τ ω from le_of_lt h)]
    · have hn : τ ω ≤ s := le_of_not_gt h
      rw [indicator_of_notMem h, stoppedProcess_eq_of_ge hn, stoppedProcess_eq_of_ge
        (hn.trans (WithTop.coe_le_coe.mpr hst)), sub_self]
  have hA' : MeasurableSet[((isStoppingTime_const 𝓕 t).min hτ).measurableSpace] (A ∩ B) := by
    refine ⟨le_iSup 𝓕 s _ (hA.inter hB), fun u ↦ ?_⟩
    rcases le_or_gt s u with h | h
    · exact (𝓕.mono h _ (hA.inter hB)).inter (((isStoppingTime_const 𝓕 t).min hτ) u)
    · let : MeasurableSpace Ω := 𝓕 u
      suffices A ∩ B ∩ {ω | min (↑t) (τ ω) ≤ u} = ∅ by
        rw [this]
        exact MeasurableSet.empty
      exact eq_empty_of_forall_notMem fun ω hω ↦
        (lt_min (WithTop.coe_lt_coe.mpr (h.trans_le hst))
          ((WithTop.coe_lt_coe.mpr h).trans hω.1.2)).not_ge hω.2
  have ht : ∫ ω in A ∩ B, MeasureTheory.stoppedProcess S τ t ω ∂P =
      ∫ ω in A ∩ B, S t ω ∂P := (hv t).2 _ hA'
  rw [← sub_eq_zero, ← integral_sub (hi s).integrableOn (hi t).integrableOn, he,
    setIntegral_indicator (𝓕.le s B hB),
    integral_sub (hm.integrable s).integrableOn (hi t).integrableOn, ht,
    hm.setIntegral_eq hst (hA.inter hB), sub_self]

/-- The stopped process with the time-zero indicator used by `ProbabilityTheory.Locally`
is also a martingale. -/
public theorem Martingale.stoppedIndicator_of_rightContinuous (hm : Martingale S 𝓕 P)
    (hc : ∀ ω s, ContinuousWithinAt (fun u ↦ S u ω) (Ici s) s)
    (hτ : IsStoppingTime 𝓕 τ) :
    Martingale (MeasureTheory.stoppedProcess (fun t ↦ {ω | ⊥ < τ ω}.indicator (S t)) τ) 𝓕 P := by
  rw [stoppedProcess_indicator_comm']
  have hg := hm.stoppedProcess_of_rightContinuous hc hτ
  let B := {ω | ⊥ < τ ω}
  have hB (t : ι) : MeasurableSet[𝓕 t] B :=
    𝓕.mono bot_le _ (hτ.measurableSet_gt ⊥)
  have hb := 𝓕.le ⊥ _ (hB ⊥)
  have ha (t) := (hg.stronglyAdapted t).indicator (hB t)
  have hi (t) := (hg.integrable t).indicator hb
  refine ⟨ha, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) (hi t)
    (fun _ _ _ ↦ (hi s).integrableOn) ?_ (ha s).aestronglyMeasurable).symm
  intro A hA _
  rw [setIntegral_indicator hb, setIntegral_indicator hb]
  exact hg.setIntegral_eq hst (hA.inter (hB s))

omit [SecondCountableTopology ι] [DenselyOrdered ι] in
/-- Right continuity is preserved by stopping with a time-zero indicator. -/
public lemma rightContinuous_stoppedIndicator
    (hc : ∀ ω s, ContinuousWithinAt (fun u ↦ S u ω) (Ici s) s) (τ : Ω → WithTop ι)
    (ω : Ω) (s : ι) : ContinuousWithinAt
      (fun u ↦ stoppedProcess (fun t ↦ {ω | ⊥ < τ ω}.indicator (S t)) τ u ω) (Ici s) s := by
  rw [stoppedProcess_indicator_comm']
  by_cases hw : ω ∈ {ω | ⊥ < τ ω}
  · simp only [indicator_of_mem hw]
    cases he : τ ω using WithTop.recTopCoe with
    | top => simpa [stoppedProcess, he] using hc ω s
    | coe a =>
      simp only [stoppedProcess, he, ← WithTop.coe_min,
        WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
      exact ContinuousWithinAt.comp (f := fun x ↦ min x a) (hc ω (min s a))
        (continuousWithinAt_id.min continuousWithinAt_const) (fun _ hu ↦ min_le_min_right _ hu)
  · simp only [indicator_of_notMem hw]
    exact continuousWithinAt_const

/-- Right-continuous real martingales form a stable class for localization. -/
public theorem isStable_rightContinuous_martingale (𝓕 : Filtration ι m) (P : Measure Ω)
    [IsFiniteMeasure P] : ProbabilityTheory.IsStable 𝓕
      (fun Y : ι → Ω → ℝ ↦ Martingale Y 𝓕 P ∧
        ∀ ω s, ContinuousWithinAt (fun u ↦ Y u ω) (Ici s) s) := by
  rintro Y ⟨hm, hc⟩ τ hτ
  exact ⟨hm.stoppedIndicator_of_rightContinuous hc hτ, rightContinuous_stoppedIndicator hc τ⟩

end MeasureTheory
