/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

public import MathEconLibExamples.Econometrics.BoundedExclusion
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Confidence regions for slopes under bounded exclusion

`BoundedExclusion` gives the slopes compatible with a population reduced form `ΔQ` and first stage
`ΔP` when the exclusion restriction may fail by at most `δ`. Here both contrasts are estimated. The
input is a joint confidence box: intervals of radii `r.1` and `r.2` around the two estimates. The
reported region is the set of slopes compatible with some pair of contrasts in the box,

  `{β | |x.1 - β * x.2| ≤ δ + r.1 + |β| * r.2}`.

No estimate is divided by the first stage, so the instrument may be weak or irrelevant.

## Main statements

* `projection_eq`: for a nonnegative exclusion bound and nonnegative radii, the region is exactly
  the projection of the box, so it includes no slope that every pair in the box rules out.
* `region_subset_Icc`, `region_eq_union`, `region_eq_Ici`, `region_eq_univ_iff`, and
  `region_eq_empty_iff`: the region is bounded when the first-stage interval excludes zero. If the
  reduced form exceeds `δ + r.1`, the region is two half-lines when that interval has zero in its
  interior, one half-line when it touches zero at an endpoint, and empty when the first stage is
  fixed at zero. It is the whole line exactly when the first-stage interval contains zero and the
  reduced form is at most `δ + r.1` in size. `region_neg` and `region_neg_neg` give the other signs.
* `failure_le`: on the event that the box contains the true contrasts, the region contains the
  whole identified set at every `δ`. A researcher may therefore vary `δ` after seeing the data, with
  no further correction.
* `forall_slopes_subset_region_iff`: three inequalities that hold exactly when the region covers
  the identified set at every `δ`. This can happen even when the box misses the true contrasts.
* `box_miss` and `failure_le_normal`: the exact probability that the box misses, for independent
  normal estimates with known variances and fixed radii. It bounds the probability of failing to
  cover the identified set, and it does not depend on the first stage.

## Scope

Calibrating the box is a separate task. `failure_le` accepts any joint method, including radii that
depend on the sample. It assumes no measurability, so in general it bounds the outer measure of the
failure event. `measurableSet_failure` shows that this event is measurable when the estimates and
radii are. The region can be conservative, both for a single slope and for the identified set:
a box can miss the true contrast pair but contain its sign reversal, which generates exactly the
same identified sets at every `δ`. Direct inversion of a test for each slope, as in Anderson and
Rubin (1949), is not formalized here.

## References

Timothy G. Conley, Christian B. Hansen, and Peter E. Rossi (2012), *Plausibly Exogenous*,
*Review of Economics and Statistics* **94**(1), 260–272.
[DOI: 10.1162/REST_a_00139](https://doi.org/10.1162/REST_a_00139).
The paper motivates the bound on the direct effect. The projection here differs from its union of
confidence regions over values of that effect.

T. W. Anderson and Herman Rubin (1949), *Estimation of the Parameters of a Single Equation in a
Complete System of Stochastic Equations*, *Annals of Mathematical Statistics* **20**(1), 46–63.
[DOI: 10.1214/aoms/1177730090](https://doi.org/10.1214/aoms/1177730090).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal Pointwise

namespace MathEconLib.Examples.Econometrics.BoundedExclusionInference

/-- Slopes compatible with a reduced form, a first stage, and an exclusion bound. -/
def slopes (δ : ℝ) (p : ℝ × ℝ) : Set ℝ := {β | |p.1 - β * p.2| ≤ δ}

/-- Reduced forms and first stages within the radii of the estimates. -/
def box (r x : ℝ × ℝ) : Set (ℝ × ℝ) := {p | |x.1 - p.1| ≤ r.1 ∧ |x.2 - p.2| ≤ r.2}

/-- The reported region: the reduced-form error is constant and the first-stage error grows
with the slope. -/
def region (δ : ℝ) (r x : ℝ × ℝ) : Set ℝ := {β | |x.1 - β * x.2| ≤ δ + r.1 + |β| * r.2}

/-- `slopes` is the identified set of the bounded-exclusion model. -/
theorem identifiedSlopes_eq {Ω : Type*} [Fintype Ω] (D : BinaryInstrumentData Ω) (δ : ℝ) :
    D.identifiedSlopes δ = slopes δ (D.reducedForm, D.firstStage) :=
  Set.ext fun _ => D.mem_identifiedSlopes_iff

theorem projection_subset (δ : ℝ) (r x : ℝ × ℝ) : ⋃ p ∈ box r x, slopes δ p ⊆ region δ r x := by
  simp only [Set.iUnion_subset_iff]
  rintro p ⟨h1, h2⟩ β hβ
  have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg β)
  rw [← abs_mul] at h3
  change |p.1 - β * p.2| ≤ δ at hβ
  change |x.1 - β * x.2| ≤ δ + r.1 + |β| * r.2
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2, hβ.1, hβ.2]

/-- The reported region is exactly the projection, so no slope incompatible with every pair in the
box is included. -/
theorem projection_eq {δ : ℝ} {r : ℝ × ℝ} (hδ : 0 ≤ δ) (h1 : 0 ≤ r.1) (h2 : 0 ≤ r.2)
    (x : ℝ × ℝ) : ⋃ p ∈ box r x, slopes δ p = region δ r x := by
  refine (projection_subset δ r x).antisymm fun β hβ => ?_
  obtain ⟨σ, hσ, hβσ⟩ : ∃ σ : ℝ, |σ| ≤ 1 ∧ β * σ = |β| := by
    rcases le_total 0 β with h | h
    · exact ⟨1, by simp, by rw [abs_of_nonneg h, mul_one]⟩
    · exact ⟨-1, by simp, by rw [abs_of_nonpos h, mul_neg_one]⟩
  change |x.1 - β * x.2| ≤ δ + r.1 + |β| * r.2 at hβ
  obtain ⟨k, hk, hkS⟩ : ∃ k : ℝ, |k| ≤ 1 ∧ k * (δ + r.1 + |β| * r.2) = x.1 - β * x.2 := by
    have hS : 0 ≤ δ + r.1 + |β| * r.2 := by positivity
    rcases hS.eq_or_lt with h | h
    · exact ⟨0, by simp, by rw [← h] at hβ ⊢; simp [abs_nonpos_iff.mp hβ]⟩
    · exact ⟨_, by rw [abs_div, abs_of_pos h]; exact div_le_one_of_le₀ hβ hS,
        div_mul_cancel₀ _ h.ne'⟩
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨(x.1 - k * r.1, x.2 + k * σ * r.2), ⟨?_, ?_⟩, ?_⟩
  · change |x.1 - (x.1 - k * r.1)| ≤ r.1
    rw [sub_sub_cancel, abs_mul, abs_of_nonneg h1]
    exact mul_le_of_le_one_left h1 hk
  · change |x.2 - (x.2 + k * σ * r.2)| ≤ r.2
    rw [sub_add_cancel_left, abs_neg, abs_mul, abs_mul, abs_of_nonneg h2]
    exact mul_le_of_le_one_left h2 ((mul_le_of_le_one_left (abs_nonneg _) hk).trans hσ)
  · change |x.1 - k * r.1 - β * (x.2 + k * σ * r.2)| ≤ δ
    have e : x.1 - k * r.1 - β * (x.2 + k * σ * r.2) = k * δ := by
      linear_combination -hkS - k * r.2 * hβσ
    rw [e, abs_mul, abs_of_nonneg hδ]
    exact mul_le_of_le_one_left hδ hk

/-! ### Shape of the region -/

/-- A first-stage interval that excludes zero gives a bounded region. -/
theorem region_subset_Icc {δ : ℝ} {r x : ℝ × ℝ} (h : r.2 < |x.2|) :
    region δ r x ⊆ Set.Icc (-((|x.1| + (δ + r.1)) / (|x.2| - r.2)))
      ((|x.1| + (δ + r.1)) / (|x.2| - r.2)) := by
  intro β hβ
  change |x.1 - β * x.2| ≤ δ + r.1 + |β| * r.2 at hβ
  have h' := abs_sub_abs_le_abs_sub (β * x.2) x.1
  rw [abs_sub_comm, abs_mul] at h'
  exact abs_le.mp ((le_div_iff₀ (sub_pos.mpr h)).mpr (by linarith))

/-- If the first-stage interval straddles zero and the reduced form is positive, the region is
two half-lines on opposite sides of zero. -/
theorem region_eq_union {δ : ℝ} {r x : ℝ × ℝ} (h2 : |x.2| < r.2) (h1 : δ + r.1 < x.1)
    (hδ : 0 ≤ δ + r.1) :
    region δ r x = Set.Iic (-((x.1 - (δ + r.1)) / (r.2 - x.2))) ∪
      Set.Ici ((x.1 - (δ + r.1)) / (r.2 + x.2)) := by
  obtain ⟨hl, hu⟩ := abs_lt.mp h2
  ext β
  change |x.1 - β * x.2| ≤ δ + r.1 + |β| * r.2 ↔ β ≤ _ ∨ _ ≤ β
  rw [le_neg, div_le_iff₀ (by linarith : 0 < r.2 - x.2), div_le_iff₀ (by linarith : 0 < r.2 + x.2),
    abs_le]
  rcases le_total 0 β with h | h
  · rw [abs_of_nonneg h]
    have a := mul_nonneg h (by linarith : 0 ≤ r.2 - x.2)
    exact ⟨fun H => Or.inr (by linarith [H.2]),
      fun H => ⟨by linarith, H.elim (fun H => by linarith) fun H => by linarith⟩⟩
  · rw [abs_of_nonpos h]
    have a := mul_nonneg (neg_nonneg.mpr h) (by linarith : 0 ≤ r.2 + x.2)
    exact ⟨fun H => Or.inl (by linarith [H.2]),
      fun H => ⟨by linarith, H.elim (fun H => by linarith) fun H => by linarith⟩⟩

/-- Reversing the sign of the reduced form reflects the region. -/
theorem region_neg (δ : ℝ) (r x : ℝ × ℝ) : region δ r (-x.1, x.2) = -region δ r x := by
  ext β
  change |-x.1 - β * x.2| ≤ δ + r.1 + |β| * r.2 ↔ |x.1 - -β * x.2| ≤ δ + r.1 + |-β| * r.2
  rw [abs_neg β, ← abs_neg (-x.1 - β * x.2)]
  ring_nf

/-- Reversing both signs leaves the region unchanged. -/
theorem region_neg_neg (δ : ℝ) (r x : ℝ × ℝ) : region δ r (-x.1, -x.2) = region δ r x := by
  ext β
  change |-x.1 - β * -x.2| ≤ δ + r.1 + |β| * r.2 ↔ |x.1 - β * x.2| ≤ δ + r.1 + |β| * r.2
  rw [← abs_neg (-x.1 - β * -x.2)]
  ring_nf

/-- If the first-stage interval has zero as its left endpoint and the reduced form is positive, the
region is one half-line. -/
theorem region_eq_Ici {δ : ℝ} {r x : ℝ × ℝ} (h : x.2 = r.2) (h2 : 0 < r.2) (h1 : δ + r.1 < x.1)
    (hδ : 0 ≤ δ + r.1) :
    region δ r x = Set.Ici ((x.1 - (δ + r.1)) / (2 * r.2)) := by
  ext β
  change |x.1 - β * x.2| ≤ δ + r.1 + |β| * r.2 ↔ _ ≤ β
  rw [div_le_iff₀ (by positivity), abs_le, h]
  rcases le_total 0 β with hβ | hβ
  · rw [abs_of_nonneg hβ]
    exact ⟨fun H => by linarith [H.2], fun H => ⟨by linarith, by linarith⟩⟩
  · rw [abs_of_nonpos hβ]
    have a := mul_nonneg (neg_nonneg.mpr hβ) h2.le
    exact ⟨fun H => by linarith [H.2], fun H => by linarith⟩

/-- Every slope is ruled out exactly when the first stage is fixed at zero and the reduced form
exceeds its allowance. -/
theorem region_eq_empty_iff {δ : ℝ} {r x : ℝ × ℝ} (hδ : 0 ≤ δ + r.1) (h2 : 0 ≤ r.2) :
    region δ r x = ∅ ↔ x.2 = 0 ∧ r.2 = 0 ∧ δ + r.1 < |x.1| := by
  constructor
  · intro h
    have H (β : ℝ) : δ + r.1 + |β| * r.2 < |x.1 - β * x.2| :=
      not_le.mp fun hβ => (h ▸ hβ : β ∈ (∅ : Set ℝ))
    have hx : x.2 = 0 := by
      by_contra hx
      have := H (x.1 / x.2)
      rw [div_mul_cancel₀ _ hx, sub_self, abs_zero] at this
      exact this.not_ge (by positivity)
    have hr : r.2 = 0 := by
      by_contra hr
      have := H (|x.1| / r.2)
      rw [hx, mul_zero, sub_zero, abs_of_nonneg (by positivity), div_mul_cancel₀ _ hr] at this
      linarith
    exact ⟨hx, hr, by simpa using H 0⟩
  · rintro ⟨hx, hr, h⟩
    refine Set.eq_empty_of_forall_notMem fun β hβ => ?_
    change |x.1 - β * x.2| ≤ δ + r.1 + |β| * r.2 at hβ
    rw [hx, hr, mul_zero, mul_zero, sub_zero, add_zero] at hβ
    exact h.not_ge hβ

/-- Nothing is ruled out exactly when both intervals reach zero, up to the exclusion bound. -/
theorem region_eq_univ_iff {δ : ℝ} {r x : ℝ × ℝ} :
    region δ r x = Set.univ ↔ |x.1| ≤ δ + r.1 ∧ |x.2| ≤ r.2 := by
  constructor
  · intro h
    have h0 : (0 : ℝ) ∈ region δ r x := h ▸ Set.mem_univ _
    refine ⟨by simpa [region] using h0, le_of_not_gt fun h2 => ?_⟩
    obtain ⟨b, hb⟩ := exists_gt ((|x.1| + (δ + r.1)) / (|x.2| - r.2))
    exact absurd (region_subset_Icc h2 (h ▸ Set.mem_univ b)).2 (not_le_of_gt hb)
  · rintro ⟨h1, h2⟩
    refine Set.eq_univ_of_forall fun β => ?_
    change |x.1 - β * x.2| ≤ δ + r.1 + |β| * r.2
    refine (abs_sub _ _).trans (add_le_add h1 ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg β)

/-! ### Coverage -/

/-- The region covers the slope sets of the pair `p` at every exclusion bound exactly under three
inequalities. The first two compare the sizes of the contrasts, and the third compares their ratios
without dividing by the first stage. They hold whenever the box contains `p`, but they can also
hold when it does not. -/
theorem forall_slopes_subset_region_iff {p r x : ℝ × ℝ} :
    (∀ δ, slopes δ p ⊆ region δ r x) ↔
      |x.1| ≤ |p.1| + r.1 ∧ |x.2| ≤ |p.2| + r.2 ∧
        |p.2 * x.1 - p.1 * x.2| ≤ |p.2| * r.1 + |p.1| * r.2 := by
  have key : (∀ δ, slopes δ p ⊆ region δ r x) ↔
      ∀ β, |x.1 - β * x.2| ≤ |p.1 - β * p.2| + r.1 + |β| * r.2 :=
    ⟨fun h β => h _ (le_refl |p.1 - β * p.2|), fun h δ β (hβ : |p.1 - β * p.2| ≤ δ) =>
      (h β).trans (by linarith)⟩
  rw [key]
  constructor
  · intro h
    have h2 : |x.2| ≤ |p.2| + r.2 := by
      by_contra! hc
      have hg : 0 < |x.2| - |p.2| - r.2 := by linarith
      set b := (|x.1| + |p.1| + |r.1| + 1) / (|x.2| - |p.2| - r.2) with hb
      have hb0 : 0 < b := by positivity
      have hm : b * (|x.2| - |p.2| - r.2) = |x.1| + |p.1| + |r.1| + 1 := div_mul_cancel₀ _ hg.ne'
      have e := h b
      have e1 := abs_sub_abs_le_abs_sub (b * x.2) x.1
      have e2 := abs_sub p.1 (b * p.2)
      rw [abs_sub_comm, abs_mul, abs_of_pos hb0] at e1
      rw [abs_mul, abs_of_pos hb0] at e2
      rw [abs_of_pos hb0] at e
      linarith [le_abs_self r.1]
    refine ⟨by simpa using h 0, h2, ?_⟩
    rcases eq_or_ne p.2 0 with hp | hp
    · have := mul_le_mul_of_nonneg_left h2 (abs_nonneg p.1)
      simpa [hp, abs_mul] using this
    · have e := mul_le_mul_of_nonneg_left (h (p.1 / p.2)) (abs_nonneg p.2)
      rw [div_mul_cancel₀ _ hp, sub_self, abs_zero, zero_add, ← abs_mul, abs_div, mul_add,
        ← mul_assoc, mul_div_cancel₀ _ (abs_ne_zero.mpr hp)] at e
      convert e using 2
      field_simp
  · rintro ⟨h1, h2, h3⟩ β
    have hs := (abs_sub x.1 (β * x.2)).trans_eq (by rw [abs_mul])
    have h2' := mul_le_mul_of_nonneg_left h2 (abs_nonneg β)
    have h3' := mul_le_mul_of_nonneg_left h3 (abs_nonneg β)
    have ht := abs_nonneg (p.1 - β * p.2)
    have h1t := mul_le_mul_of_nonneg_left h1 ht
    have h2t := mul_le_mul_of_nonneg_left h2 ht
    have h : |p.1 - β * p.2| = |p.1| + |β| * |p.2| ∨ |p.1 - β * p.2| = |p.1| - |β| * |p.2| ∨
        |p.1 - β * p.2| = |β| * |p.2| - |p.1| := by
      rw [← abs_mul]
      grind
    rcases h with h | h | h
    · linarith
    · rcases (abs_nonneg p.1).eq_or_lt with h0 | h0
      · linarith [mul_nonneg (abs_nonneg β) (abs_nonneg p.2)]
      · have e := abs_add_le (β * (p.2 * x.1 - p.1 * x.2)) ((p.1 - β * p.2) * x.1)
        rw [show β * (p.2 * x.1 - p.1 * x.2) + (p.1 - β * p.2) * x.1 =
          p.1 * (x.1 - β * x.2) by ring, abs_mul, abs_mul β, abs_mul (p.1 - β * p.2)] at e
        refine le_of_mul_le_mul_left (e.trans ?_) h0
        rw [h] at h1t ⊢
        linarith
    · rcases (abs_nonneg p.2).eq_or_lt with h0 | h0
      · rw [← h0] at h h2'
        linarith [abs_nonneg p.1]
      · have e := abs_add_le (p.2 * x.1 - p.1 * x.2) ((p.1 - β * p.2) * x.2)
        rw [show p.2 * x.1 - p.1 * x.2 + (p.1 - β * p.2) * x.2 = p.2 * (x.1 - β * x.2) by ring,
          abs_mul p.2, abs_mul (p.1 - β * p.2)] at e
        refine le_of_mul_le_mul_left (e.trans ?_) h0
        rw [h] at h2t ⊢
        linarith

/-- Any joint calibration of the two moments covers the sharp slope set at every exclusion bound.
The estimates and radii need not be measurable; the bound is then one on outer measure. -/
theorem failure_le {Ω S : Type*} [Fintype Ω] (D : BinaryInstrumentData Ω)
    [MeasurableSpace S] (μ : Measure S) [IsFiniteMeasure μ] (x r : S → ℝ × ℝ) :
    μ.real {s | ∃ δ, ¬ D.identifiedSlopes δ ⊆ region δ (r s) (x s)} ≤
      μ.real {s | (D.reducedForm, D.firstStage) ∉ box (r s) (x s)} := by
  refine measureReal_mono ?_
  rintro s ⟨δ, h⟩ hp
  exact h ((identifiedSlopes_eq D δ).subset.trans
    ((Set.subset_biUnion_of_mem hp).trans (projection_subset _ _ _)))

/-- With measurable estimates and radii, the event that the region misses part of the slope sets of
the pair `p` is measurable. This corollary and the next one were suggested and first proved by Sven
Hardy Benson. -/
theorem measurableSet_slopes_failure {S : Type*} [MeasurableSpace S] {x r : S → ℝ × ℝ}
    (hx : Measurable x) (hr : Measurable r) (p : ℝ × ℝ) :
    MeasurableSet {s | ∃ δ, ¬ slopes δ p ⊆ region δ (r s) (x s)} := by
  simp_rw [← not_forall, forall_slopes_subset_region_iff]
  measurability

/-- With measurable estimates and radii, the failure event in `failure_le` is measurable, so the
bound there is one on an ordinary probability when `μ` is a probability measure. -/
theorem measurableSet_failure {Ω S : Type*} [Fintype Ω] (D : BinaryInstrumentData Ω)
    [MeasurableSpace S] {x r : S → ℝ × ℝ} (hx : Measurable x) (hr : Measurable r) :
    MeasurableSet {s | ∃ δ, ¬ D.identifiedSlopes δ ⊆ region δ (r s) (x s)} := by
  simpa only [identifiedSlopes_eq] using measurableSet_slopes_failure hx hr _

/-- Coverage of a normal mean by an interval around it. -/
theorem normal_interval (m r : ℝ) (v : ℝ≥0) : (gaussianReal m v).real (Set.Icc (m - r) (m + r)) =
    (gaussianReal 0 v).real (Set.Icc (-r) r) := by
  have h := gaussianReal_map_add_const (μ := 0) (v := v) m
  rw [zero_add] at h
  rw [← h, map_measureReal_apply (by fun_prop) measurableSet_Icc]
  congr 1
  ext y
  simp only [Set.mem_preimage, Set.mem_Icc]
  constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

/-- Two independent normal estimates with known variances. The miss probability does not depend on
the strength of the instrument. -/
theorem box_miss (p r : ℝ × ℝ) (v : ℝ≥0 × ℝ≥0) :
    ((gaussianReal p.1 v.1).prod (gaussianReal p.2 v.2)).real {x | p ∉ box r x} =
      1 - (gaussianReal 0 v.1).real (Set.Icc (-r.1) r.1) *
        (gaussianReal 0 v.2).real (Set.Icc (-r.2) r.2) := by
  have hs : {x | p ∉ box r x} =
      (Set.Icc (p.1 - r.1) (p.1 + r.1) ×ˢ Set.Icc (p.2 - r.2) (p.2 + r.2))ᶜ := by
    ext x
    simp only [box, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_prod, Set.mem_Icc, abs_le]
    constructor <;> refine mt fun h => ?_ <;> obtain ⟨⟨_, _⟩, _, _⟩ := h <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  rw [hs, probReal_compl_eq_one_sub (measurableSet_Icc.prod measurableSet_Icc),
    measureReal_prod_prod, normal_interval, normal_interval]

/-- The probability of missing part of a sharp slope set at some exclusion bound is at most the
probability that the box misses, whatever the strength of the instrument. -/
theorem failure_le_normal {Ω : Type*} [Fintype Ω] (D : BinaryInstrumentData Ω) (r : ℝ × ℝ)
    (v : ℝ≥0 × ℝ≥0) :
    ((gaussianReal D.reducedForm v.1).prod (gaussianReal D.firstStage v.2)).real
        {x | ∃ δ, ¬ D.identifiedSlopes δ ⊆ region δ r x} ≤
      1 - (gaussianReal 0 v.1).real (Set.Icc (-r.1) r.1) *
        (gaussianReal 0 v.2).real (Set.Icc (-r.2) r.2) :=
  (failure_le D _ id fun _ => r).trans
    (box_miss (D.reducedForm, D.firstStage) r v).le

end MathEconLib.Examples.Econometrics.BoundedExclusionInference
