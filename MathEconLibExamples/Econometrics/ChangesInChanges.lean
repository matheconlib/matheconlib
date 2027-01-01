/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

public import MathEconLib.Econometrics.Identification
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.UpperLower.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Point identification in changes-in-changes

A control group and a treated group are observed before and after a policy that reaches only the
treated group. Changes-in-changes recovers the whole law of the outcome that the treated group
would have had without the policy. It uses three observed laws: the outcomes of the control group
in both periods, and the outcomes of the treated group before the policy.

Each unit has a real latent index. Without the policy, the outcome is one function `pre` of the
index before the policy and another function `post` after it. Both functions are common to the two
groups, `pre` is strictly increasing, and `post` is nondecreasing. The latent law may differ
between groups. Neither law needs a density, so atoms and gaps are allowed.

The counterfactual law is point identified when every interval of baseline outcomes without
control units also has no treated units (`isPointIdentified_counterfactual`). The interval may be
a single point. This condition concerns the observed laws, so it is a hypothesis on the data and
not a part of the model. The counterfactual distribution function at `y` is then the treated
baseline mass of the outcomes whose control rank is at most the control distribution function at
`y` after the policy (`counterfactual_Iic`). No quantile function is needed.

The proof compares lower sets. Each compatible model has a lower set of baseline outcomes whose
control mass is the control distribution function at `y`, and whose treated mass is the
counterfactual one (`exists_isLowerSet`). Lower sets are nested. Two of them with the same control
mass therefore differ by an interval without control units, and the condition makes their treated
masses equal.

For given latent laws, the condition is also necessary if the control group is to determine the
counterfactual law for every nondecreasing `post`
(`intervalAbsolutelyContinuous_iff_forall_map_eq`). It is not necessary for one given triple of
observed laws, as `gap_identified` shows. When it fails, however, the observed laws may be
compatible with several counterfactual laws, as in `persistentGap_not_identified`.

## Laws with atoms

The condition on intervals is equivalent to two requirements on the baseline laws: the support of
the treated law is contained in the support of the control law, and every atom of the treated law
is an atom of the control law. If neither law has atoms, only the support inclusion remains. With
atoms, the support inclusion alone is not enough. This equivalence is a remark and is not proved
here.

## Assumptions behind the model

The model starts from the laws of group and period cells. To read it as a statement about
potential outcomes, assume the following.

* Consistency: the three cells show untreated outcomes.
* No anticipation: the later policy does not change baseline outcomes of the treated group.
* Common production: within a period, the same function gives the untreated outcome in both
  groups.
* Stable groups: the latent law of each group is the same in both periods.

The condition on intervals concerns population laws. Two samples from laws without atoms generally
violate it. The result identifies the law of an untreated outcome, not the law of individual
treatment effects.

## References

Susan Athey and Guido W. Imbens (2006), [Identification and Inference in Nonlinear
Difference-in-Differences Models](https://doi.org/10.1111/j.1468-0262.2006.00668.x),
*Econometrica* **74**(2), 431–497. The identification result corresponds to
Theorem 3.1. Their Assumption 3.2 makes both outcome functions strictly increasing, while `post`
may be flat here. The latent laws are arbitrary, and the condition on intervals takes the place of
the support condition in Assumption 3.4. The result applies to discrete outcomes only when the
condition on intervals holds, so it does not replace their bounds for discrete outcomes. Those
bounds, their quantile formula, and estimation are not covered.
-/

@[expose] public section

open MathEconLib.Identification MeasureTheory Set

namespace MathEconLib.Examples.Econometrics.ChangesInChanges

/-- Latent laws of the two groups, and the untreated outcome in each period as a function of the
latent index. -/
structure Model where
  /-- The latent law of the control group. -/
  control : Measure ℝ
  /-- The latent law of the treated group. -/
  treated : Measure ℝ
  /-- The outcome before the policy. -/
  pre : ℝ → ℝ
  /-- The untreated outcome after the policy. -/
  post : ℝ → ℝ
  [isProbabilityMeasure_control : IsProbabilityMeasure control]
  [isProbabilityMeasure_treated : IsProbabilityMeasure treated]

attribute [instance] Model.isProbabilityMeasure_control Model.isProbabilityMeasure_treated

/-- Models with a strictly increasing baseline outcome and a nondecreasing later one. -/
def monotoneModels : Set Model := {m | StrictMono m.pre ∧ Monotone m.post}

/-- The three observed laws of untreated outcomes. -/
@[ext]
structure Cells where
  /-- The control group before the policy. -/
  controlPre : Measure ℝ
  /-- The control group after the policy. -/
  controlPost : Measure ℝ
  /-- The treated group before the policy. -/
  treatedPre : Measure ℝ

/-- The observed laws that a model generates. -/
noncomputable def cells (m : Model) : Cells where
  controlPre := m.control.map m.pre
  controlPost := m.control.map m.post
  treatedPre := m.treated.map m.pre

/-- The law of the treated group's outcome after the policy, had it not been treated. -/
noncomputable def counterfactual (m : Model) : Measure ℝ := m.treated.map m.post

/-- Every interval that is null under `μ` is null under `ν`. Single points count as intervals. -/
def IntervalAbsolutelyContinuous (ν μ : Measure ℝ) : Prop :=
  ∀ s : Set ℝ, s.OrdConnected → μ s = 0 → ν s = 0

variable {m : Model} {p : Cells} {μ ν : Measure ℝ}

/-- Absolute continuity is sufficient for the condition on intervals. -/
theorem _root_.MeasureTheory.Measure.AbsolutelyContinuous.intervalAbsolutelyContinuous
    (h : ν ≪ μ) : IntervalAbsolutelyContinuous ν μ :=
  fun _ _ hs ↦ h hs

/-! ### One lower set carries both masses -/

/-- A compatible model has a lower set of baseline outcomes whose control mass is the control
distribution function at `y` after the policy, and whose treated mass is the counterfactual one.
-/
theorem exists_isLowerSet (hm : m ∈ monotoneModels) (y : ℝ) :
    ∃ B, IsLowerSet B ∧ (cells m).controlPre B = (cells m).controlPost (Iic y) ∧
      (cells m).treatedPre B = counterfactual m (Iic y) := by
  obtain ⟨hpre, hpost⟩ := hm
  have hB := (lowerClosure (m.pre '' (m.post ⁻¹' Iic y))).lower
  have h : m.pre ⁻¹' (lowerClosure (m.pre '' (m.post ⁻¹' Iic y)) : Set ℝ) = m.post ⁻¹' Iic y := by
    ext u
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, huv⟩
      exact (hpost (hpre.le_iff_le.mp huv)).trans hv
    · exact fun hu ↦ ⟨_, ⟨u, hu, rfl⟩, le_rfl⟩
  refine ⟨_, hB, ?_, ?_⟩ <;> simp only [cells, counterfactual] <;>
    rw [Measure.map_apply hpre.monotone.measurable hB.ordConnected.measurableSet, h,
      Measure.map_apply hpost.measurable measurableSet_Iic]

/-- Under the condition on intervals, lower sets with equal control mass have equal treated mass.
-/
theorem IntervalAbsolutelyContinuous.measure_eq [IsFiniteMeasure μ]
    (h : IntervalAbsolutelyContinuous ν μ) {B C : Set ℝ} (hB : IsLowerSet B) (hC : IsLowerSet C)
    (hBC : μ B = μ C) : ν B = ν C := by
  wlog hsub : B ⊆ C generalizing B C
  · exact (this hC hB hBC.symm ((hB.total hC).resolve_left hsub)).symm
  have hμ : μ (C \ B) = 0 := by
    rw [measure_sdiff hsub hB.ordConnected.measurableSet.nullMeasurableSet (measure_ne_top _ _),
      hBC, tsub_self]
  refine (measure_mono hsub).antisymm ?_
  calc
    ν C = ν (B ∪ C \ B) := by rw [union_sdiff_cancel hsub]
    _ ≤ ν B + ν (C \ B) := measure_union_le _ _
    _ = ν B := by
      have hν : ν (C \ B) = 0 := h _ (hC.ordConnected.inter hB.compl.ordConnected) hμ
      rw [hν, add_zero]

/-! ### Identification -/

/-- If no treated baseline outcomes lie in intervals without controls, the observed laws determine
the whole counterfactual law. -/
theorem isPointIdentified_counterfactual (hp : ∃ m ∈ monotoneModels, cells m = p)
    (h : IntervalAbsolutelyContinuous p.treatedPre p.controlPre) :
    IsPointIdentified monotoneModels cells counterfactual p := by
  obtain ⟨m, hm, rfl⟩ := hp
  refine isPointIdentified_iff.mpr ⟨m, hm, rfl, fun k hk hkm ↦ ?_⟩
  have : IsFiniteMeasure (cells m).controlPre := by unfold cells; infer_instance
  have : IsFiniteMeasure (counterfactual k) := by unfold counterfactual; infer_instance
  refine Measure.ext_of_Iic _ _ fun y ↦ ?_
  obtain ⟨B, hB, hB0, hB1⟩ := exists_isLowerSet hm y
  obtain ⟨C, hC, hC0, hC1⟩ := exists_isLowerSet hk y
  rw [hkm] at hC0 hC1
  rw [← hB1, ← hC1]
  exact h.measure_eq hC hB (hC0.trans hB0.symm)

/-- Points of rank at most `c` have mass at most `c`. -/
private theorem measure_rank_le (μ : Measure ℝ) (c : ENNReal) : μ {x | μ (Iic x) ≤ c} ≤ c := by
  by_cases hmax : ∃ b, μ (Iic b) ≤ c ∧ ∀ x, μ (Iic x) ≤ c → x ≤ b
  · obtain ⟨b, hb, hx⟩ := hmax
    exact (measure_mono (t := Iic b) fun x h ↦ hx x h).trans hb
  push Not at hmax
  have hsub : {x | μ (Iic x) ≤ c} ⊆ ⋃ r : {r : ℚ // μ (Iic (r : ℝ)) ≤ c}, Iic (r.1 : ℝ) := by
    intro x hx
    obtain ⟨w, hw, hxw⟩ := hmax x hx
    obtain ⟨r, hxr, hrw⟩ := exists_rat_btwn hxw
    exact mem_iUnion.mpr ⟨⟨r, (measure_mono (Iic_subset_Iic.mpr hrw.le)).trans hw⟩, hxr.le⟩
  refine (measure_mono hsub).trans ?_
  rw [Directed.measure_iUnion (Monotone.directed_le fun a b hab ↦
    Iic_subset_Iic.mpr (by exact_mod_cast hab))]
  exact iSup_le fun r ↦ r.2

/-- The counterfactual distribution function in terms of the observed laws. The formula holds at
every `y`, with no quantile and no convention at the endpoints. -/
theorem counterfactual_Iic (hm : m ∈ monotoneModels)
    (h : IntervalAbsolutelyContinuous (cells m).treatedPre (cells m).controlPre) (y : ℝ) :
    counterfactual m (Iic y) =
      (cells m).treatedPre {x | (cells m).controlPre (Iic x) ≤ (cells m).controlPost (Iic y)} := by
  have : IsFiniteMeasure (cells m).controlPre := by unfold cells; infer_instance
  obtain ⟨B, hB, hB0, hB1⟩ := exists_isLowerSet hm y
  rw [← hB1, ← hB0]
  refine h.measure_eq hB (fun a b hba ha ↦ (measure_mono (Iic_subset_Iic.mpr hba)).trans ha) ?_
  exact (measure_mono fun x hx ↦ measure_mono fun z hz ↦ hB hz hx).antisymm (measure_rank_le _ _)

/-! ### Necessity for given latent laws -/

/-- For given latent laws, the control group's later law determines the counterfactual law for
every nondecreasing outcome function exactly when the condition on intervals holds. -/
theorem intervalAbsolutelyContinuous_iff_forall_map_eq [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IntervalAbsolutelyContinuous ν μ ↔
      ∀ g h : ℝ → ℝ, Monotone g → Monotone h → μ.map g = μ.map h → ν.map g = ν.map h := by
  classical
  constructor
  · intro hac g h hg hh hgh
    refine Measure.ext_of_Iic _ _ fun y ↦ ?_
    have hy := congrArg (· (Iic y)) hgh
    simp only [Measure.map_apply hg.measurable measurableSet_Iic,
      Measure.map_apply hh.measurable measurableSet_Iic] at hy ⊢
    exact hac.measure_eq ((IsLowerSet.Iic y).preimage hg) ((IsLowerSet.Iic y).preimage hh) hy
  · intro H s hs hμ
    -- Two outcome functions that differ only on `s`: one steps up before `s`, the other after it.
    have hmono {W : Set ℝ} (hW : IsUpperSet W) : Monotone (W.indicator (1 : ℝ → ℝ)) := by
      intro x y hxy
      by_cases hx : x ∈ W
      · simp [hx, hW hxy hx]
      · rw [indicator_of_notMem hx]
        exact indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hU : IsUpperSet (upperClosure s : Set ℝ) := (upperClosure s).upper
    have hV : IsUpperSet ((upperClosure s : Set ℝ) \ s) := by
      rintro x y hxy ⟨⟨a, ha, hax⟩, hxs⟩
      exact ⟨⟨a, ha, hax.trans hxy⟩, fun hy ↦ hxs (hs.out ha hy ⟨hax, hxy⟩)⟩
    have heq := H _ _ (hmono hV) (hmono hU) <| Measure.map_congr <| by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hμ] with x hx
      by_cases hxU : x ∈ (upperClosure s : Set ℝ) <;> simp [hx, hxU]
    have hone (W : Set ℝ) : W.indicator (1 : ℝ → ℝ) ⁻¹' {1} = W := by
      ext x
      by_cases hx : x ∈ W <;> simp [hx]
    have hmass := congrArg (· {1}) heq
    simp only [Measure.map_apply (hmono hV).measurable (measurableSet_singleton _),
      Measure.map_apply (hmono hU).measurable (measurableSet_singleton _), hone] at hmass
    have hadd := measure_inter_add_sdiff (μ := ν) (upperClosure s : Set ℝ) hs.measurableSet
    rw [inter_eq_self_of_subset_right subset_upperClosure, hmass] at hadd
    exact (ENNReal.add_left_inj (measure_ne_top ν _)).mp (hadd.trans (zero_add _).symm)

/-! ### Examples with atoms -/

/-- The law with mass `v` at `a` and mass `w` at `b`. -/
noncomputable def twoPoint (v w : ENNReal) (a b : ℝ) : Measure ℝ :=
  v • Measure.dirac a + w • Measure.dirac b

theorem isProbabilityMeasure_twoPoint {v w : ENNReal} (h : v + w = 1) (a b : ℝ) :
    IsProbabilityMeasure (twoPoint v w a b) :=
  ⟨by simp [twoPoint, h]⟩

theorem map_twoPoint {f : ℝ → ℝ} (hf : Measurable f) (v w : ENNReal) (a b : ℝ) :
    (twoPoint v w a b).map f = twoPoint v w (f a) (f b) := by
  rw [twoPoint, Measure.map_add _ _ hf, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' hf, Measure.map_dirac' hf, twoPoint] <;> exact hf.aemeasurable

theorem integral_twoPoint {v w : ENNReal} (hv : v ≠ ⊤) (hw : w ≠ ⊤) (a b : ℝ) :
    ∫ x, x ∂twoPoint v w a b = v.toReal * a + w.toReal * b := by
  rw [twoPoint, integral_add_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
  · exact (integrable_dirac (by simp)).smul_measure hv
  · exact (integrable_dirac (by simp)).smul_measure hw

/-- Outcomes `0` and `1` are equally common among controls, and become `1` and `3`. A quarter of
the treated group starts at `0`, and the rest at `1`. -/
noncomputable def unequalGrowth : Cells where
  controlPre := twoPoint (1 / 2) (1 / 2) 0 1
  controlPost := twoPoint (1 / 2) (1 / 2) 1 3
  treatedPre := twoPoint (1 / 4) (3 / 4) 0 1

/-- The counterfactual law keeps the treated group's weights and takes the controls' later
outcomes. -/
theorem unequalGrowth_identified :
    identifiedSet monotoneModels cells counterfactual unequalGrowth =
      {twoPoint (1 / 4) (3 / 4) 1 3} := by
  have h2 : (1 / 2 : ENNReal) + 1 / 2 = 1 := ENNReal.add_halves 1
  have h4 : (1 / 4 : ENNReal) + 3 / 4 = 1 := by
    rw [ENNReal.div_add_div_same, show (1 : ENNReal) + 3 = 4 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  let m : Model :=
    { control := twoPoint (1 / 2) (1 / 2) 0 1
      treated := twoPoint (1 / 4) (3 / 4) 0 1
      pre := id
      post := fun x ↦ 2 * x + 1
      isProbabilityMeasure_control := isProbabilityMeasure_twoPoint h2 0 1
      isProbabilityMeasure_treated := isProbabilityMeasure_twoPoint h4 0 1 }
  have hpost : Measurable fun x : ℝ ↦ 2 * x + 1 := by fun_prop
  have hm : m ∈ monotoneModels := ⟨strictMono_id, fun x y hxy ↦ by dsimp only [m]; linarith⟩
  have hcells : cells m = unequalGrowth := by
    ext1 <;> simp only [cells, m, unequalGrowth, Measure.map_id, map_twoPoint hpost]
    norm_num
  have hcf : counterfactual m = twoPoint (1 / 4) (3 / 4) 1 3 := by
    simp only [counterfactual, m, map_twoPoint hpost]
    norm_num
  have hac : IntervalAbsolutelyContinuous unequalGrowth.treatedPre unequalGrowth.controlPre := by
    refine Measure.AbsolutelyContinuous.intervalAbsolutelyContinuous fun s hs ↦ ?_
    simp only [unequalGrowth, twoPoint, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, add_eq_zero, mul_eq_zero] at hs ⊢
    have h : (1 / 2 : ENNReal) ≠ 0 := by simp
    exact ⟨Or.inr (hs.1.resolve_left h), Or.inr (hs.2.resolve_left h)⟩
  obtain ⟨t, ht⟩ := isPointIdentified_counterfactual ⟨m, hm, hcells⟩ hac
  have hmem : counterfactual m ∈ identifiedSet monotoneModels cells counterfactual unequalGrowth :=
    mem_identifiedSet.mpr ⟨m, hm, hcells, rfl⟩
  rw [ht, mem_singleton_iff] at hmem
  rw [ht, ← hmem, hcf]

/-- The identified counterfactual mean is `5 / 2`. Adding the controls' mean change to the treated
baseline mean, as under parallel trends, gives `9 / 4`. -/
theorem unequalGrowth_means :
    ∫ x, x ∂twoPoint (1 / 4) (3 / 4) 1 3 = 5 / 2 ∧
      ∫ x, x ∂unequalGrowth.treatedPre +
        (∫ x, x ∂unequalGrowth.controlPost - ∫ x, x ∂unequalGrowth.controlPre) = 9 / 4 := by
  have h2 : (1 / 2 : ENNReal) ≠ ⊤ := by finiteness
  have h4 : (1 / 4 : ENNReal) ≠ ⊤ := by finiteness
  have h34 : (3 / 4 : ENNReal) ≠ ⊤ := by finiteness
  simp only [unequalGrowth, integral_twoPoint h2 h2, integral_twoPoint h4 h34, ENNReal.toReal_div]
  norm_num

/-- Controls start at `-1` or `1` and all end at `0`, while every treated unit starts at `0`. -/
noncomputable def gap : Cells where
  controlPre := twoPoint (1 / 2) (1 / 2) (-1) 1
  controlPost := Measure.dirac 0
  treatedPre := Measure.dirac 0

/-- The condition on intervals fails, yet the counterfactual law is point identified. Controls on
both sides of the treated outcome end at `0`, so monotonicity leaves no other value. -/
theorem gap_identified :
    ¬ IntervalAbsolutelyContinuous gap.treatedPre gap.controlPre ∧
      identifiedSet monotoneModels cells counterfactual gap = {Measure.dirac 0} := by
  have h2 : (1 / 2 : ENNReal) + 1 / 2 = 1 := ENNReal.add_halves 1
  constructor
  · intro h
    have := h {0} ordConnected_singleton (by simp [gap, twoPoint])
    simp [gap] at this
  let m : Model :=
    { control := twoPoint (1 / 2) (1 / 2) (-1) 1
      treated := Measure.dirac 0
      pre := id
      post := fun _ ↦ 0
      isProbabilityMeasure_control := isProbabilityMeasure_twoPoint h2 (-1) 1 }
  have hcells : cells m = gap := by
    have := isProbabilityMeasure_twoPoint h2 (-1) 1
    ext1 <;> simp only [cells, m, gap, Measure.map_id, Measure.map_const, measure_univ, one_smul]
  refine eq_singleton_iff_unique_mem.mpr
    ⟨mem_identifiedSet.mpr ⟨m, ⟨strictMono_id, monotone_const⟩, hcells, ?_⟩, ?_⟩
  · simp [counterfactual, m]
  intro _ ht
  obtain ⟨k, ⟨hpre, hpost⟩, hk, rfl⟩ := mem_identifiedSet.mp ht
  have hkpre : k.control.map k.pre = gap.controlPre := congrArg Cells.controlPre hk
  have hkpost : k.control.map k.post = Measure.dirac 0 := congrArg Cells.controlPost hk
  have hktr : k.treated.map k.pre = Measure.dirac 0 := congrArg Cells.treatedPre hk
  -- A control atom at baseline outcome `c` has a latent index whose later outcome is `0`.
  have hatom (c : ℝ) (hc : gap.controlPre {c} ≠ 0) : ∃ u, k.pre u = c ∧ k.post u = 0 := by
    by_contra! h
    refine hc ?_
    rw [← hkpre, Measure.map_apply hpre.monotone.measurable (measurableSet_singleton c)]
    refine measure_mono_null (t := k.post ⁻¹' {0}ᶜ) (fun u hu ↦ h u hu) ?_
    rw [← Measure.map_apply hpost.measurable (measurableSet_singleton 0).compl, hkpost]
    simp
  obtain ⟨a, ha, ha0⟩ := hatom (-1) (by simp [gap, twoPoint])
  obtain ⟨b, hb, hb0⟩ := hatom 1 (by simp [gap, twoPoint])
  have hae : ∀ᵐ u ∂k.treated, k.pre u = 0 := by
    rw [ae_iff]
    change k.treated (k.pre ⁻¹' {0}ᶜ) = 0
    rw [← Measure.map_apply hpre.monotone.measurable (measurableSet_singleton 0).compl, hktr]
    simp
  have hpost0 : k.post =ᵐ[k.treated] fun _ ↦ 0 := by
    filter_upwards [hae] with u hu
    have hau : a ≤ u := (hpre.lt_iff_lt.mp (by rw [ha, hu]; norm_num)).le
    have hub : u ≤ b := (hpre.lt_iff_lt.mp (by rw [hb, hu]; norm_num)).le
    exact (hb0 ▸ hpost hub).antisymm (ha0 ▸ hpost hau)
  rw [counterfactual, Measure.map_congr hpost0, Measure.map_const, measure_univ, one_smul]

/-- Controls start at `-1` or `1` and stay there, while every treated unit starts at `0`. -/
noncomputable def persistentGap : Cells where
  controlPre := twoPoint (1 / 2) (1 / 2) (-1) 1
  controlPost := twoPoint (1 / 2) (1 / 2) (-1) 1
  treatedPre := Measure.dirac 0

/-- The condition on intervals fails, and the counterfactual law is not point identified. The
treated units may join the controls at `-1` or those at `1`, and the observed laws do not tell
which. -/
theorem persistentGap_not_identified :
    Measure.dirac (-1) ∈ identifiedSet monotoneModels cells counterfactual persistentGap ∧
      Measure.dirac 1 ∈ identifiedSet monotoneModels cells counterfactual persistentGap ∧
      ¬ IsPointIdentified monotoneModels cells counterfactual persistentGap := by
  have h2 : (1 / 2 : ENNReal) + 1 / 2 = 1 := ENNReal.add_halves 1
  have hmem {f : ℝ → ℝ} (hf : Monotone f) (ha : f (-1) = -1) (hb : f 1 = 1) {c : ℝ}
      (hc : f 0 = c) :
      Measure.dirac c ∈ identifiedSet monotoneModels cells counterfactual persistentGap := by
    subst hc
    let m : Model :=
      { control := twoPoint (1 / 2) (1 / 2) (-1) 1
        treated := Measure.dirac 0
        pre := id
        post := f
        isProbabilityMeasure_control := isProbabilityMeasure_twoPoint h2 (-1) 1 }
    refine mem_identifiedSet.mpr ⟨m, ⟨strictMono_id, hf⟩, ?_, Measure.map_dirac' hf.measurable 0⟩
    ext1 <;> simp only [cells, m, persistentGap, Measure.map_id, map_twoPoint hf.measurable, ha, hb]
  have hlow : Measure.dirac (-1) ∈
      identifiedSet monotoneModels cells counterfactual persistentGap := by
    have hf : Monotone fun x : ℝ ↦ if x < 1 then (-1 : ℝ) else 1 := by
      intro x y hxy
      dsimp only
      split_ifs <;> linarith
    exact hmem hf (by norm_num) (by norm_num) (by norm_num)
  have hhigh : Measure.dirac 1 ∈
      identifiedSet monotoneModels cells counterfactual persistentGap := by
    have hf : Monotone fun x : ℝ ↦ if x ≤ -1 then (-1 : ℝ) else 1 := by
      intro x y hxy
      dsimp only
      split_ifs <;> linarith
    exact hmem hf (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hlow, hhigh, fun ⟨t, ht⟩ ↦ ?_⟩
  rw [ht, mem_singleton_iff] at hlow hhigh
  have := congrArg (· {(1 : ℝ)}) (hlow.trans hhigh.symm)
  norm_num at this

end MathEconLib.Examples.Econometrics.ChangesInChanges
