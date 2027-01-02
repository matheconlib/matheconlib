/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityBand
public import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityPanel
import Mathlib.Tactic.Linarith

/-!
# Sharp sensitivity sets for several controls

Each control bounds the same ATT. The result is sharp because one potential outcome
schedule fits the *whole* panel and all restrictions at once. An empty intersection
refutes the joint population restrictions. Feasibility cannot establish parallel trends.

`boundedSet_eq` covers arbitrary real outcomes in a known closed interval, with no other
support restrictions. Discrete or binary potential outcomes can impose further constraints.
-/

@[expose] public section

open MathEconLib.Probability
namespace MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity.Design

variable {Ω C : Type*} [Fintype Ω] {D : Panel Ω} (A : Design D C)

/-- The same schedule must satisfy the drift bound for every control. -/
def Fits (δ : C → ℝ) (Y : Schedule Ω) : Prop :=
  Consistent D Y ∧ A.Limited Y ∧ ∀ c, |A.gap Y c| ≤ δ c

/-- All group-time effects compatible with the observed panel and the restrictions. -/
def identifiedSet (δ : C → ℝ) : Set ℝ :=
  {θ | ∃ Y : Schedule Ω, A.Fits δ Y ∧ A.att Y = θ}

theorem att_mem_band {δ : C → ℝ} {Y : Schedule Ω} (h : A.Fits δ Y) :
    A.att Y ∈ band A.contrast δ := by
  intro c
  rw [A.contrast_eq h.1 h.2.1 c, add_sub_cancel_left]
  exact h.2.2 c

/-- A single completion witnesses every restriction simultaneously. -/
theorem completion_fits {δ : C → ℝ} {θ : ℝ} (h : θ ∈ band A.contrast δ) :
    A.Fits δ (A.completion θ) := by
  refine ⟨A.completion_consistent θ, A.completion_limited θ, fun c => ?_⟩
  have hc := h c
  rw [A.contrast_eq (A.completion_consistent θ) (A.completion_limited θ) c,
    A.att_completion, add_sub_cancel_left] at hc
  exact hc

/-- Exact identification without an initial latent fit or any distributional assumptions
on the unobserved outcomes. The population can have arbitrary finite weights. -/
theorem identifiedSet_eq (δ : C → ℝ) : A.identifiedSet δ = band A.contrast δ := by
  ext θ
  constructor
  · rintro ⟨Y, hy, rfl⟩
    exact A.att_mem_band hy
  · intro h
    exact ⟨A.completion θ, A.completion_fits h, A.att_completion θ⟩

/-- The target change cancels in the feasibility test. This is a restriction on
differences in *observed control trends* alone. -/
theorem compatible_iff [Finite C] [Nonempty C] (δ : C → ℝ) :
    (A.identifiedSet δ).Nonempty ↔ ∀ c d,
      |mean D (A.control d) (A.hc d) (D.observed A.t - D.observed A.b) -
       mean D (A.control c) (A.hc c) (D.observed A.t - D.observed A.b)| ≤ δ c + δ d := by
  rw [A.identifiedSet_eq, band_nonempty_iff]
  simp only [← A.contrast_sub]
  constructor
  · intro h c d
    rw [abs_le]
    constructor <;> linarith only [h c d, h d c]
  · intro h c d
    linarith only [(abs_le.mp (h c d)).2]

/-- The smallest common tolerance that can fit every comparison is half the range
of the observed contrasts. The endpoint counts as feasible. -/
theorem common_compatible_iff [Fintype C] [Nonempty C] (ρ : ℝ) :
    (A.identifiedSet (fun _ => ρ)).Nonempty ↔
      (Finset.univ.sup' Finset.univ_nonempty A.contrast -
        Finset.univ.inf' Finset.univ_nonempty A.contrast) / 2 ≤ ρ := by
  rw [A.identifiedSet_eq, commonRadius_nonempty_iff]

/-- With exactly one control this recovers the usual interval around its DiD. -/
theorem single_control [Unique C] (δ : C → ℝ) :
    A.identifiedSet δ = Set.Icc (A.contrast default - δ default)
      (A.contrast default + δ default) := by
  rw [A.identifiedSet_eq]
  exact band_eq_Icc_of_extrema _ _ default default
    (fun i => by rw [Subsingleton.elim i (default : C)])
    (fun i => by rw [Subsingleton.elim i (default : C)])

/-- A bounded potential outcome must lie in the same real interval at every date
and under every adoption history. -/
def boundedSet (δ : C → ℝ) (L U : ℝ) : Set ℝ :=
  {θ | ∃ Y : Schedule Ω, A.Fits δ Y ∧ A.att Y = θ ∧
    ∀ k s i, Y k s i ∈ Set.Icc L U}

/-- Sharp intersection with the outcome-support bound. The target's untreated mean
can be attained by assigning the same admissible value to every treated unit. -/
theorem boundedSet_eq (δ : C → ℝ) {L U : ℝ}
    (obs : ∀ s i, D.observed s i ∈ Set.Icc L U) :
    A.boundedSet δ L U =
      band A.contrast δ ∩ Set.Icc (A.post - U) (A.post - L) := by
  ext θ
  constructor
  · rintro ⟨Y, h, rfl, hs⟩
    refine ⟨A.att_mem_band h, ?_⟩
    rw [A.att_eq h.1]
    let p := D.law.conditionalOn {i | D.cohort i = some A.g} A.hg
    have hl : L ≤ mean D (some A.g) A.hg (Y none A.t) := by
      exact (p.expect_const L).symm.le.trans
        (p.expect_mono (fun _ => L) (Y none A.t) fun i => (hs none A.t i).1)
    have hu : mean D (some A.g) A.hg (Y none A.t) ≤ U := by
      exact (p.expect_mono (Y none A.t) (fun _ => U) fun i => (hs none A.t i).2).trans
        (p.expect_const U).le
    exact ⟨sub_le_sub_left hu _, sub_le_sub_left hl _⟩
  · rintro ⟨h, hlo, hhi⟩
    refine ⟨A.completion θ, A.completion_fits h, A.att_completion θ, ?_⟩
    intro k s i
    unfold completion
    split
    · exact ⟨by linarith only [hhi], by linarith only [hlo]⟩
    · exact obs s i

end MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity.Design
