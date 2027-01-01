/-
Copyright (c) 2027 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.StaggeredDiD.JointFrontier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-!
# Several controls with one shared target baseline effect

A common departure can move a compatible effect interval. Allowing an arbitrarily
large common shift cannot repair conflicting restrictions on the controls.
Each control has its own two departure allowances and an optional link between
them. Taking the link allowance equal to their sum recovers separate bounds.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity.Joint

variable {C : Type*}

/-- The comparison-specific adverse allowance after enforcing the link. -/
def radius (r c k : C → ℝ) (i : C) : ℝ := min (r i + c i) (k i)

/-- Each comparison can have a distinct pair of departures. One table of reference
means forces the baseline effect to be common to all of them. -/
def multi (r c k : C → ℝ) (a : ℝ) : Rule C :=
  ⟨{z | ∀ i, z i ∈ linked (r i) a (c i) (k i)}⟩

variable [Nonempty C] (y : Cells C) {r c k : C → ℝ} {a : ℝ}

/-- Intersect first to identify the change in the target effect. Only then add
the shared baseline effect to obtain its level. -/
theorem mem_multi (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, 0 ≤ c i) (θ : ℝ) :
    θ ∈ identify (multi r c k a) Effect.att y ↔
      ∃ b : ℝ, |b| ≤ a ∧ θ - b ∈ band y.contrast (radius r c k) := by
  rw [mem_att_iff]
  constructor
  · rintro ⟨z, hz, ⟨b, hb⟩, hd⟩
    obtain ⟨j⟩ := ‹Nonempty C›
    have hbase : |(z j).baseline| ≤ a := (hz j).1.2.1
    rw [hb j] at hbase
    refine ⟨b, hbase, fun i ↦ ?_⟩
    have he : y.contrast i - (θ - b) = (z i).trend - (z i).comparison := by
      rw [hd i, Departure.bias, hb i]
      linarith
    rw [he]
    exact le_min (residual_bound (hz i).1) (hz i).2
  · rintro ⟨b, hb, h⟩
    choose t q ht hq he using fun i ↦
      exists_residual (r i) (c i) (k i) (y.contrast i - (θ - b)) (hr i) (hc i) (h i)
    refine ⟨fun i ↦ ⟨t i, b, q i⟩, ?_, ⟨b, fun _ ↦ rfl⟩, ?_⟩
    · intro i
      refine ⟨⟨ht i, hb, hq i⟩, ?_⟩
      change |t i - q i| ≤ k i
      rw [he i]
      exact (h i).trans (min_le_right _ _)
    · intro i
      change y.contrast i = θ + (t i - b - q i)
      linarith [he i]

/-- Feasibility depends only on comparison-specific departures. -/
theorem multi_nonempty (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, 0 ≤ c i) (ha : 0 ≤ a) :
    (identify (multi r c k a) Effect.att y).Nonempty ↔
      (band y.contrast (radius r c k)).Nonempty := by
  constructor
  · rintro ⟨θ, hθ⟩
    obtain ⟨b, _, h⟩ := (mem_multi y hr hc θ).mp hθ
    exact ⟨θ - b, h⟩
  · rintro ⟨θ, hθ⟩
    exact ⟨θ, (mem_multi y hr hc θ).mpr ⟨0, by simpa using ha, by simpa using hθ⟩⟩

/-- With exact baseline effects, the existing sensitivity band is recovered. -/
theorem multi_zero_baseline (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, 0 ≤ c i) :
    identify (multi r c k 0) Effect.att y = band y.contrast (radius r c k) := by
  ext θ
  rw [mem_multi y hr hc]
  simp [abs_nonpos_iff]

/-- Collect the means used by a staggered design at its two dates. -/
noncomputable def ofDesign {Ω : Type*} [Fintype Ω] {D : Panel Ω} (A : Design D C) : Cells C where
  targetBase := mean D (some A.g) A.hg (D.observed A.b)
  targetPost := mean D (some A.g) A.hg (D.observed A.t)
  controlBase i := mean D (A.control i) (A.hc i) (D.observed A.b)
  controlPost i := mean D (A.control i) (A.hc i) (D.observed A.t)

/-- The original staggered ATT set is recovered when both effect departures vanish.
The two models may have different latent worlds, but their answer to this query agrees. -/
theorem recover_trend_att {Ω : Type*} [Fintype Ω] {D : Panel Ω}
    (A : Design D C) (hr : ∀ i, 0 ≤ r i) :
    identify (multi r (fun _ ↦ 0) r 0) Effect.att (ofDesign A) =
      identify (TrendBounds.mk A r) Effect.att D.observed := by
  rw [multi_zero_baseline _ hr (fun _ ↦ le_rfl), identify_trend_att]
  have he : (ofDesign A).contrast = A.contrast := by
    funext i
    simp only [Cells.contrast, ofDesign, Design.contrast, mean_sub]
  rw [he]
  have hrad : radius r (fun _ ↦ 0) r = r := by funext i; simp [radius]
  rw [hrad]

variable [Fintype C]

/-- Compatibility includes equality at both endpoints. -/
theorem multi_compatible_iff (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, 0 ≤ c i) (ha : 0 ≤ a) :
    (identify (multi r c k a) Effect.att y).Nonempty ↔
      lowerEndpoint y.contrast (radius r c k) ≤ upperEndpoint y.contrast (radius r c k) := by
  rw [multi_nonempty y hr hc ha, band_eq_Icc, Set.nonempty_Icc]

/-- The common shift widens the interval only once compatibility has been established. -/
theorem multi_att (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, 0 ≤ c i) (ha : 0 ≤ a)
    (h : lowerEndpoint y.contrast (radius r c k) ≤ upperEndpoint y.contrast (radius r c k)) :
    identify (multi r c k a) Effect.att y =
      Set.Icc (lowerEndpoint y.contrast (radius r c k) - a)
        (upperEndpoint y.contrast (radius r c k) + a) := by
  ext θ
  rw [mem_multi y hr hc, band_eq_Icc]
  set L := lowerEndpoint y.contrast (radius r c k)
  set U := upperEndpoint y.contrast (radius r c k)
  constructor
  · rintro ⟨b, hb, hl, hu⟩
    obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hl, hu⟩
    refine ⟨max (-a) (θ - U), abs_le.mpr ⟨le_max_left _ _, max_le (by linarith)
      (by linarith)⟩, ?_, ?_⟩
    · have hm : max (-a) (θ - U) ≤ θ - L := max_le (by linarith) (by linarith)
      linarith
    · linarith [le_max_right (-a) (θ - U)]

/-- No sign claim on an empty model. One binding comparison fixes the lower threshold. -/
theorem multi_frontier (τ : ℝ) (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, 0 ≤ c i) (ha : 0 ≤ a) :
    Above (identify (multi r c k a) Effect.att y) τ ↔
      lowerEndpoint y.contrast (radius r c k) ≤ upperEndpoint y.contrast (radius r c k) ∧
      τ + a < lowerEndpoint y.contrast (radius r c k) := by
  constructor
  · intro h
    have hle := (multi_compatible_iff y hr hc ha).mp h.1
    rw [multi_att y hr hc ha hle, above_Icc_iff] at h
    exact ⟨hle, by linarith [h.2]⟩
  · rintro ⟨hle, ht⟩
    rw [multi_att y hr hc ha hle, above_Icc_iff]
    constructor <;> linarith

omit [Fintype C] in
/-- When the conclusion survives, exhibit a comparison supporting it. When the
model is inconsistent, two conflicting inequalities suffice to witness that. -/
theorem multi_witness_iff [Finite C] (τ : ℝ) (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, 0 ≤ c i) (ha : 0 ≤ a) :
    Above (identify (multi r c k a) Effect.att y) τ ↔
      (∀ i j, y.contrast i - radius r c k i ≤ y.contrast j + radius r c k j) ∧
        ∃ i, τ + a < y.contrast i - radius r c k i := by
  let := Fintype.ofFinite C
  rw [multi_frontier y τ hr hc ha, ← multi_compatible_iff y hr hc ha,
    multi_nonempty y hr hc ha, band_nonempty_iff]
  simp only [lowerEndpoint, Finset.lt_sup'_iff, Finset.mem_univ, true_and]

end MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity.Joint
