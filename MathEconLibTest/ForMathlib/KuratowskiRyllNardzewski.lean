/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ForMathlib.KuratowskiRyllNardzewski

/-!
# Controls for Kuratowski–Ryll-Nardzewski selection and Berge measurable maximizers

Positive: constant compact feasible set in `ℝ`, jointly continuous objective —
a measurable maximizer selector exists and attains the Berge value.
Boundary: singleton feasible set, the selector is forced to that point.
Falsifier: empty values admit no selector at all; nonemptiness cannot be
dropped. (Weak measurability / closedness falsifiers require nonmeasurable
sets and are not finitary controls.)
-/

@[expose] public section

open Filter Topology
open MathEconLib

namespace MathEconLibTest.KuratowskiRyllNardzewski

/-- Constant correspondences are upper hemicontinuous. -/
private theorem upperHemicontinuous_const {Θ X : Type*} [TopologicalSpace Θ]
    [TopologicalSpace X] (s : Set X) :
    UpperHemicontinuous (fun _ : Θ => s) := by
  intro θ U hU
  exact Filter.Eventually.of_forall fun _ => hU

/-- Constant correspondences are lower hemicontinuous. -/
private theorem lowerHemicontinuous_const {Θ X : Type*} [TopologicalSpace Θ]
    [TopologicalSpace X] (s : Set X) :
    LowerHemicontinuous (fun _ : Θ => s) := by
  rw [lowerHemicontinuous_iff]
  intro θ
  rw [lowerHemicontinuousAt_iff]
  intro U _ hmeet
  exact Filter.Eventually.of_forall fun _ => hmeet

/-- Positive control: KRN selector for the constant correspondence
`C θ = [0, 1]` in the Polish space `ℝ`. -/
example : ∃ σ : ℝ → ℝ, Measurable σ ∧ ∀ θ, σ θ ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨σ, hσ, hmem⟩ :=
    exists_measurable_selection_of_upperHemicontinuous_metric
      (C := fun _ : ℝ => Set.Icc (0 : ℝ) 1)
      (upperHemicontinuous_const _)
      (fun _ => ⟨0, by norm_num⟩)
      (fun _ => isClosed_Icc)
  exact ⟨σ, hσ, hmem⟩

/-- Positive control: Berge measurable maximizer for
`f θ x = -(x - θ)^2` over `[0, 1]`; the selector is feasible, optimal, and
attains the value at every parameter. -/
theorem berge_measurable_maximizer_example : ∃ σ : ℝ → ℝ, Measurable σ ∧
    (∀ θ, σ θ ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ θ y, y ∈ Set.Icc (0 : ℝ) 1 → -(y - θ) ^ 2 ≤ -(σ θ - θ) ^ 2 := by
  obtain ⟨σ, hσ, hargmax, -⟩ :=
    Berge.exists_measurable_maximizer_selector
      (C := fun _ : ℝ => Set.Icc (0 : ℝ) 1)
      (f := fun θ x => -(x - θ) ^ 2)
      (fun _ => isCompact_Icc)
      (fun _ => ⟨0, by norm_num⟩)
      (by continuity)
      (upperHemicontinuous_const _)
      (lowerHemicontinuous_const _)
  exact ⟨σ, hσ, fun θ => (hargmax θ).1, fun θ y hy => (hargmax θ).2 y hy⟩

/-- Boundary control: singleton feasible set forces the selector. -/
example : ∃ σ : ℝ → ℝ, Measurable σ ∧ ∀ θ, σ θ = 0 := by
  obtain ⟨σ, hσ, hargmax, -⟩ :=
    Berge.exists_measurable_maximizer_selector
      (C := fun _ : ℝ => ({0} : Set ℝ))
      (f := fun θ x => θ + x)
      (fun _ => isCompact_singleton)
      (fun _ => Set.singleton_nonempty 0)
      (by continuity)
      (upperHemicontinuous_const _)
      (lowerHemicontinuous_const _)
  exact ⟨σ, hσ, fun θ => (hargmax θ).1⟩

/-- Falsifier: empty values admit no selector; the nonemptiness hypothesis
of KRN / Berge selection cannot be dropped. -/
example : ¬ ∃ σ : ℝ → ℝ, ∀ θ, σ θ ∈ (∅ : Set ℝ) := by
  rintro ⟨σ, hσ⟩
  exact hσ 0

/-- Information-order control: enlarging `[0, 1]` to `[0, 2]` weakly raises
the Berge value of `f θ x = x`, with a measurable maximizer for the enlarged
problem. -/
example :
    (∀ θ : ℝ, Berge.maxValue (fun _ : ℝ => Set.Icc (0 : ℝ) 1)
        (fun _ x => x) θ ≤
      Berge.maxValue (fun _ : ℝ => Set.Icc (0 : ℝ) 2) (fun _ x => x) θ) ∧
    ∃ σ : ℝ → ℝ, Measurable σ ∧ ∀ θ, σ θ ∈ Set.Icc (0 : ℝ) 2 := by
  obtain ⟨hmono, σ, hσ, hargmax, -⟩ :=
    Berge.measurable_maximizer_selector_and_value_mono_of_subset
      (C := fun _ : ℝ => Set.Icc (0 : ℝ) 1)
      (C' := fun _ : ℝ => Set.Icc (0 : ℝ) 2)
      (f := fun _ x => x)
      (fun _ x hx => ⟨hx.1, hx.2.trans (by norm_num)⟩)
      (fun _ => isCompact_Icc)
      (fun _ => ⟨0, by norm_num⟩)
      (fun _ => isCompact_Icc)
      (fun _ => ⟨0, by norm_num⟩)
      (by continuity)
      (upperHemicontinuous_const _)
      (lowerHemicontinuous_const _)
  exact ⟨hmono, σ, hσ, fun θ => (hargmax θ).1⟩

end MathEconLibTest.KuratowskiRyllNardzewski
