/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.Donors

/-!
# Fitting synthetic difference in differences

One least-squares problem is used twice, once with the control panel transposed.
Both intercepts are fitted. Neither problem uses outcomes in the treated post block.

Arkhangelsky, Athey, Hirshberg, Imbens and Wager (2021),
[Synthetic Difference in Differences](https://doi.org/10.1257/aer.20190159),
Algorithm 1. The two penalties below include their sample-size factors.
The unregularized time criterion can have several solutions, so we retain all
attainable estimates. These are outputs of the fitting procedure, distinct from
the causal identified set under a model of untreated outcomes.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.SyntheticDiD

variable {C I B A : Type*} [Fintype C] [Fintype I] [Fintype B] [Fintype A]
variable (ν : FinDist I) (l : FinDist B) (π : FinDist A)

/-- Match each donor's post average with its weighted pre outcomes and a free intercept. -/
def timeFit (π : FinDist A) (Y : Panel C I B A) (s : ℝ) (l : FinDist B) (b : ℝ) : Prop :=
  IsFit (fun t c ↦ Y (.inl c) (.inl t)) (fun c ↦ π.expect (fun a ↦ Y (.inl c) (.inr a)))
    s l b

/-- All point estimates obtainable by exact optimization on both axes. -/
def estimates (ν : FinDist I) (π : FinDist A) (Y : Panel C I B A) (r s : ℝ) : Set ℝ :=
  {θ | ∃ (ω : FinDist C) (l : FinDist B) (a b : ℝ),
    unitFit ν Y r ω a ∧ timeFit π Y s l b ∧ contrast ω ν l π Y = θ}

/-- A fitted time vector indexes the donor-only estimates. This is a union
over all time solutions, with no implicit rule to break ties. -/
theorem mem_estimates_iff_donor (Y : Panel C I B A) (r s θ : ℝ) :
    θ ∈ estimates ν π Y r s ↔
      ∃ (v : FinDist B) (b : ℝ), timeFit π Y s v b ∧ θ ∈ donorEstimates ν v π Y r := by
  constructor
  · rintro ⟨w, v, a, b, hw, hv, hx⟩
    exact ⟨v, b, hv, w, a, hw, hx⟩
  · rintro ⟨v, b, hv, w, a, hw, hx⟩
    exact ⟨w, v, a, b, hw, hv, hx⟩

/-- The estimator is defined for any data with donors and pre dates. -/
theorem estimates_nonempty [Nonempty C] [Nonempty B] (Y : Panel C I B A) (r s : ℝ) :
    (estimates ν π Y r s).Nonempty := by
  obtain ⟨v, b, hv⟩ := exists_fit (fun (t : B) (c : C) ↦ Y (.inl c) (.inl t))
    (fun c ↦ π.expect (fun a ↦ Y (.inl c) (.inr a))) s
  obtain ⟨θ, hθ⟩ := donorEstimates_nonempty ν v π Y r
  exact ⟨θ, (mem_estimates_iff_donor ν π Y r s θ).mpr ⟨v, b, hv, hθ⟩⟩

/-- With strictly positive penalties the fitted contrast is unique. -/
theorem estimates_unique (Y : Panel C I B A) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (estimates ν π Y r s).Subsingleton := by
  intro x hx y hy
  obtain ⟨v, b, hv, h⟩ := (mem_estimates_iff_donor ν π Y r s x).mp hx
  obtain ⟨v', b', hv', h'⟩ := (mem_estimates_iff_donor ν π Y r s y).mp hy
  rw [IsFit.weights_unique _ _ hs hv' hv] at h'
  exact donorEstimates_unique ν v π Y hr h h'

omit [Fintype I] in
/-- A change confined to treated post outcomes cannot change the time fit. -/
theorem timeFit_treatment (Y : Panel C I B A) (τ : I → A → ℝ) (s b : ℝ) :
    timeFit π (Y + treatment τ) s l b ↔ timeFit π Y s l b := by
  simp only [timeFit, Pi.add_apply, treatment, add_zero]

/-- The entire set of fitted estimates translates by the average treatment effect,
including with ties. The reverse inclusion reuses the same optimizers. -/
theorem estimates_treatment (Y : Panel C I B A) (τ : I → A → ℝ) (r s : ℝ) :
    estimates ν π (Y + treatment τ) r s =
      (fun x ↦ x + ν.expect (fun i ↦ π.expect (τ i))) '' estimates ν π Y r s := by
  ext θ
  simp only [mem_estimates_iff_donor, timeFit_treatment, donorEstimates_treatment, Set.mem_image]
  constructor
  · rintro ⟨v, b, hv, x, hx, hθ⟩
    exact ⟨x, ⟨v, b, hv, hx⟩, hθ⟩
  · rintro ⟨x, ⟨v, b, hv, hx⟩, hθ⟩
    exact ⟨v, b, hv, x, hx, hθ⟩

end MathEconLib.Examples.Econometrics.SyntheticDiD
