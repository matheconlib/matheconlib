/-
Copyright (c) 2027 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.StaggeredDiD.JointBounds
public import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityDispatch
import Mathlib.Tactic.Linarith

/-!
# Joint departures in two-date comparisons

Cells are population means under the realized and reference assignments. One target
group appears in every comparison. The target baseline effect can be nonzero, and
a comparison group need not be untreated. The observation fixes all realized means.

Sharpness is relative to unrestricted real reference means with no restrictions
beyond the supplied set of joint departures. Unit-level support constraints, an
overlap of group memberships, or restrictions on the underlying response schedules
may call for a smaller admissible model. No sampling assertion is made.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity.Joint

variable {C : Type*}

/-- The four kinds of cell mean, with a common target and controls indexed by C. -/
structure Cells (C : Type*) where
  targetBase : ℝ
  targetPost : ℝ
  controlBase : C → ℝ
  controlPost : C → ℝ

/-- Observed DiD, or the trend gap when applied to reference means. -/
def Cells.contrast (y : Cells C) (i : C) : ℝ :=
  y.targetPost - y.targetBase - (y.controlPost i - y.controlBase i)

/-- Compute all three departures from the same realized and reference cells. -/
def departures (y u : Cells C) (i : C) : Departure where
  trend := u.contrast i
  baseline := y.targetBase - u.targetBase
  comparison := (y.controlPost i - u.controlPost i) - (y.controlBase i - u.controlBase i)

/-- Keep each signed departure visible before imposing any restriction. -/
theorem contrast_eq (y u : Cells C) (i : C) :
    y.contrast i = y.targetPost - u.targetPost + (departures y u i).bias := by
  unfold Cells.contrast Departure.bias departures
  dsimp [Cells.contrast]
  linarith

/-- Any joint restriction, including nonconvex ones and cross-control links. -/
structure Rule (C : Type*) where
  allowed : Set (C → Departure)

/-- The world consists of two tables of means. Only the first is observed. -/
instance : MeanModel (Rule C) (Cells C) (Cells C × Cells C) where
  admissible R := {p | departures p.1 p.2 ∈ R.allowed}
  observe _ := Prod.fst
  untreated _ p := p.2.targetPost

instance : TreatedMean (Rule C) (Cells C) where
  post _ := Cells.targetPost

/-- A candidate effect fixes the target reference post mean. Normalize each control's
baseline effect to zero because only its change appears in the admissibility rule. -/
def completion (y : Cells C) (θ a : ℝ) (z : C → Departure) : Cells C where
  targetBase := y.targetBase - a
  targetPost := y.targetPost - θ
  controlBase := y.controlBase
  controlPost i := y.controlPost i - (z i).comparison

/-- Every compatible vector has a common reference table, including at the frontier. -/
theorem departures_completion (y : Cells C) (θ a : ℝ) (z : C → Departure)
    (hb : ∀ i, (z i).baseline = a)
    (hd : ∀ i, y.contrast i = θ + (z i).bias) :
    departures y (completion y θ a z) = z := by
  funext i
  specialize hb i
  specialize hd i
  unfold Cells.contrast Departure.bias at hd
  dsimp [departures, Cells.contrast, completion]
  generalize z i = p at *
  rcases p with ⟨t, b, c⟩
  dsimp at *
  congr 1 <;> linarith

/-- Exact projection through the public ATT query. A single baseline effect and one
jointly allowed vector must work for all comparisons. -/
theorem mem_att_iff (R : Rule C) (y : Cells C) (θ : ℝ) :
    θ ∈ identify R Effect.att y ↔
      ∃ z ∈ R.allowed, (∃ a, ∀ i, (z i).baseline = a) ∧
        ∀ i, y.contrast i = θ + (z i).bias := by
  unfold identify
  rw [MathEconLib.Identification.mem_identifiedSet]
  change (∃ p : Cells C × Cells C, departures p.1 p.2 ∈ R.allowed ∧
    p.1 = y ∧ y.targetPost - p.2.targetPost = θ) ↔ _
  constructor
  · rintro ⟨⟨o, u⟩, hz, ho, hθ⟩
    change o = y at ho
    subst o
    subst θ
    exact ⟨departures y u, hz, ⟨_, fun _ ↦ rfl⟩, contrast_eq y u⟩
  · rintro ⟨z, hz, ⟨a, hb⟩, hd⟩
    refine ⟨(y, completion y θ a z), ?_, rfl, ?_⟩
    · change departures y (completion y θ a z) ∈ R.allowed
      rw [departures_completion y θ a z hb hd]
      exact hz
    · dsimp [completion]
      linarith

/-- One comparison with an arbitrary joint restriction on the three departures. -/
def single (S : Set Departure) : Rule Unit := ⟨{z | z () ∈ S}⟩

/-- The exact ATT set can be disconnected or empty. Marginal projections need not
preserve the dependence among the three components. -/
theorem single_att (S : Set Departure) (y : Cells Unit) :
    identify (single S) Effect.att y =
      (fun b ↦ y.contrast () - b) '' (Departure.bias '' S) := by
  ext θ
  rw [mem_att_iff]
  constructor
  · rintro ⟨z, hz, _, hd⟩
    exact ⟨(z ()).bias, ⟨z (), hz, rfl⟩, by linarith [hd ()]⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
    exact ⟨fun _ ↦ z, hz, ⟨z.baseline, fun _ ↦ rfl⟩, fun _ ↦ by dsimp at *; linarith⟩

/-- Strict superiority to a benchmark requires feasibility and excludes every
jointly attainable adverse bias at or above the margin. No maximum is assumed. -/
theorem single_above_iff (S : Set Departure) (y : Cells Unit) (τ : ℝ) :
    ((identify (single S) Effect.att y).Nonempty ∧
      ∀ θ ∈ identify (single S) Effect.att y, τ < θ) ↔
    S.Nonempty ∧ ∀ z ∈ S, z.bias < y.contrast () - τ := by
  rw [single_att, Set.image_image]
  constructor
  · rintro ⟨⟨_, z, hz, rfl⟩, h⟩
    refine ⟨⟨z, hz⟩, fun v hv ↦ ?_⟩
    have h' := h _ ⟨v, hv, rfl⟩
    dsimp at h'
    linarith
  · rintro ⟨⟨z, hz⟩, h⟩
    refine ⟨⟨_, z, hz, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    dsimp
    linarith [h v hv]

end MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity.Joint
