/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gross flows for measurable populations

Apply the singleton formula for full variation to the two pushforwards. Each mover
appears once in each direction. Cancellation at a label is the smaller gross flow.
-/

@[expose] public noncomputable section

namespace MathEconLib.CausalInference.GrossFlow

open MeasureTheory MeasureTheory.Measure Finset

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

-- Local until leanprover-community/mathlib4#47847 is available in the pinned release.
/-- On a finite space with measurable singletons, the total variation distance is the
sum of absolute differences of the singleton masses. This is the unhalved normalization. -/
private lemma singleton_tv (μ ν : Measure 𝓧) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [Fintype 𝓧] [MeasurableSingletonClass 𝓧] :
    tvDist μ ν = ∑ a, |μ.real {a} - ν.real {a}| := by
  classical
  have hsingle (a : 𝓧) :
      tvDist (μ.restrict {a}) (ν.restrict {a}) = |μ.real {a} - ν.real {a}| := by
    rcases le_total (μ {a}) (ν {a}) with h | h
    · have hle : μ.restrict {a} ≤ ν.restrict {a} := by
        rw [Measure.restrict_singleton, Measure.restrict_singleton]
        intro s
        simp only [smul_apply, smul_eq_mul]
        gcongr
      rw [tvDist_of_le hle]
      simp only [Measure.real, Measure.restrict_apply_univ]
      rw [abs_of_nonpos (sub_nonpos.mpr (ENNReal.toReal_mono (measure_ne_top ν _) h))]
      ring
    · have hle : ν.restrict {a} ≤ μ.restrict {a} := by
        rw [Measure.restrict_singleton, Measure.restrict_singleton]
        intro s
        simp only [smul_apply, smul_eq_mul]
        gcongr
      rw [tvDist_of_ge hle]
      simp only [Measure.real, Measure.restrict_apply_univ]
      rw [abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono (measure_ne_top μ _) h))]
  have hfin (s : Finset 𝓧) :
      tvDist (μ.restrict (↑s : Set 𝓧)) (ν.restrict (↑s : Set 𝓧)) =
        ∑ a ∈ s, |μ.real {a} - ν.real {a}| := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have h₁ : ({a} : Set 𝓧) ∩ ↑(insert a s) = {a} := by
        ext x
        simp
      have h₂ : ({a} : Set 𝓧)ᶜ ∩ ↑(insert a s) = ↑s := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff,
          Finset.mem_coe, Finset.mem_insert]
        grind
      have h := tvDist_restrict_add_compl
        (μ := μ.restrict (↑(insert a s) : Set 𝓧))
        (ν := ν.restrict (↑(insert a s) : Set 𝓧)) (measurableSet_singleton a)
      simp only [Measure.restrict_restrict (measurableSet_singleton a),
        Measure.restrict_restrict (measurableSet_singleton a).compl, h₁, h₂] at h
      rw [← h, hsingle, ih, Finset.sum_insert ha]
  simpa using hfin (Finset.univ : Finset 𝓧)

variable {Ω C : Type*} [MeasurableSpace Ω] [MeasurableSpace C]
  [MeasurableSingletonClass C] [Fintype C] (μ : Measure Ω) [IsFiniteMeasure μ]
  (X Y : Ω → C)

/-- Mass moving out of category c at the contrast X to Y. Reverse X and Y for entries. -/
def outflow (c : C) : ℝ := μ.real ((X ⁻¹' {c}) \ (Y ⁻¹' {c}))

theorem sum_outflow (hx : Measurable X) (hy : Measurable Y) :
    ∑ c, outflow μ X Y c = μ.real {ω | X ω ≠ Y ω} := by
  let f := fun c ↦ (X ⁻¹' {c}) \ (Y ⁻¹' {c})
  have hd : Pairwise (Function.onFun Disjoint f) := by
    intro a b hab
    exact Set.disjoint_left.mpr fun ω ha hb ↦ hab ((show X ω = a from ha.1).symm.trans hb.1)
  have hu : (⋃ c, f c) = {ω | X ω ≠ Y ω} := by
    ext ω
    simp [f, ne_comm]
  rw [← hu, measureReal_iUnion_fintype hd (fun c ↦
    (hx (measurableSet_singleton c)).diff (hy (measurableSet_singleton c)))]
  rfl

omit [Fintype C] in
theorem change_eq (hx : Measurable X) (hy : Measurable Y) (c : C) :
    (μ.map Y).real {c} - (μ.map X).real {c} = outflow μ Y X c - outflow μ X Y c := by
  have h₁ := measureReal_inter_add_sdiff (μ := μ) (s := X ⁻¹' {c}) (hy (measurableSet_singleton c))
  have h₂ := measureReal_inter_add_sdiff (μ := μ) (s := Y ⁻¹' {c}) (hx (measurableSet_singleton c))
  rw [Set.inter_comm] at h₂
  have hm (Z : Ω → C) (hz : Measurable Z) : (μ.map Z).real {c} = μ.real (Z ⁻¹' {c}) := by
    rw [measureReal_def, Measure.map_apply hz (measurableSet_singleton c)]
    rfl
  rw [hm X hx, hm Y hy, ← h₁, ← h₂]
  unfold outflow
  ring

theorem cancellation (hx : Measurable X) (hy : Measurable Y) :
    μ.real {ω | X ω ≠ Y ω} - tvDist (μ.map X) (μ.map Y) / 2 =
      ∑ c, min (outflow μ Y X c) (outflow μ X Y c) := by
  rw [tvDist_comm, singleton_tv]
  have he (c : C) :
      min (outflow μ Y X c) (outflow μ X Y c) =
        (outflow μ Y X c + outflow μ X Y c - |(μ.map Y).real {c} - (μ.map X).real {c}|) / 2 := by
    rw [change_eq μ X Y hx hy]
    rcases le_total (outflow μ Y X c) (outflow μ X Y c) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  simp_rw [he]
  simp only [div_eq_mul_inv]
  rw [← sum_mul, sum_sub_distrib, sum_add_distrib, sum_outflow μ X Y hx hy,
    sum_outflow μ Y X hy hx, show {ω | Y ω ≠ X ω} = {ω | X ω ≠ Y ω} by ext; simp [ne_comm]]
  ring

omit [Fintype C] in
theorem tight_iff [Finite C] (hx : Measurable X) (hy : Measurable Y) :
    μ.real {ω | X ω ≠ Y ω} = tvDist (μ.map X) (μ.map Y) / 2 ↔
      ∀ c, outflow μ Y X c = 0 ∨ outflow μ X Y c = 0 := by
  let := Fintype.ofFinite C
  have hn (Z W : Ω → C) (c : C) : 0 ≤ outflow μ Z W c := measureReal_nonneg
  rw [← sub_eq_zero, cancellation μ X Y hx hy, sum_eq_zero_iff_of_nonneg
    (fun c _ ↦ le_min (hn Y X c) (hn X Y c))]
  simp only [mem_univ, forall_const]
  exact forall_congr' fun c ↦ by
    have := hn X Y c
    have := hn Y X c
    grind

omit [Fintype C] in
theorem entry_of_tight [Finite C] (hx : Measurable X) (hy : Measurable Y)
    (h : μ.real {ω | X ω ≠ Y ω} = tvDist (μ.map X) (μ.map Y) / 2) (c : C) :
    outflow μ Y X c = max 0 ((μ.map Y).real {c} - (μ.map X).real {c}) := by
  rw [change_eq μ X Y hx hy]
  rcases (tight_iff μ X Y hx hy).mp h c with he | he
  · rw [he, max_eq_left (sub_nonpos.mpr (show 0 ≤ outflow μ X Y c from measureReal_nonneg))]
  rw [he, sub_zero, max_eq_right (show 0 ≤ outflow μ Y X c from measureReal_nonneg)]

end MathEconLib.CausalInference.GrossFlow
