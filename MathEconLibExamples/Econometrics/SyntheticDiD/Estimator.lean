/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.Basic
public import MathEconLibExamples.Econometrics.SyntheticDiD.Fit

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
variable (ω : FinDist C) (ν : FinDist I) (l : FinDist B) (π : FinDist A)

/-- Match treated pre outcomes with a weighted donor average and a free intercept. -/
def unitFit (ν : FinDist I) (Y : Panel C I B A) (r : ℝ) (ω : FinDist C) (a : ℝ) : Prop :=
  IsFit (fun c b ↦ Y (.inl c) (.inl b)) (fun b ↦ ν.expect (fun i ↦ Y (.inr i) (.inl b)))
    r ω a

/-- Match each donor's post average with its weighted pre outcomes and a free intercept. -/
def timeFit (π : FinDist A) (Y : Panel C I B A) (s : ℝ) (l : FinDist B) (b : ℝ) : Prop :=
  IsFit (fun t c ↦ Y (.inl c) (.inl t)) (fun c ↦ π.expect (fun a ↦ Y (.inl c) (.inr a)))
    s l b

/-- All point estimates obtainable by exact optimization on both axes. -/
def estimates (ν : FinDist I) (π : FinDist A) (Y : Panel C I B A) (r s : ℝ) : Set ℝ :=
  {θ | ∃ (ω : FinDist C) (l : FinDist B) (a b : ℝ),
    unitFit ν Y r ω a ∧ timeFit π Y s l b ∧ contrast ω ν l π Y = θ}

/-- The estimator is defined for any data with donors and pre dates. -/
theorem estimates_nonempty [Nonempty C] [Nonempty B] (Y : Panel C I B A) (r s : ℝ) :
    (estimates ν π Y r s).Nonempty := by
  obtain ⟨w, a, hw⟩ := exists_fit (fun (c : C) (b : B) ↦ Y (.inl c) (.inl b))
    (fun b ↦ ν.expect (fun i ↦ Y (.inr i) (.inl b))) r
  obtain ⟨v, b, hv⟩ := exists_fit (fun (t : B) (c : C) ↦ Y (.inl c) (.inl t))
    (fun c ↦ π.expect (fun a ↦ Y (.inl c) (.inr a))) s
  exact ⟨_, w, v, a, b, hw, hv, rfl⟩

/-- With strictly positive penalties the fitted contrast is unique. -/
theorem estimates_unique (Y : Panel C I B A) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (estimates ν π Y r s).Subsingleton := by
  rintro _ ⟨w, v, a, b, hw, hv, rfl⟩ _ ⟨w', v', a', b', hw', hv', rfl⟩
  have ew : w = w' := IsFit.weights_unique _ _ hr hw hw'
  have ev : v = v' := IsFit.weights_unique _ _ hs hv hv'
  rw [ew, ev]

omit [Fintype A] in
/-- A change confined to treated post outcomes cannot change the unit fit. -/
theorem unitFit_treatment (Y : Panel C I B A) (τ : I → A → ℝ) (r a : ℝ) :
    unitFit ν (Y + treatment τ) r ω a ↔ unitFit ν Y r ω a := by
  simp only [unitFit, Pi.add_apply, treatment, add_zero]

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
  simp only [estimates, Set.mem_ofPred_eq, unitFit_treatment, timeFit_treatment,
    contrast_add, contrast_treatment, Set.mem_image]
  constructor
  · rintro ⟨w, v, a, b, hw, hv, hθ⟩
    exact ⟨_, ⟨w, v, a, b, hw, hv, rfl⟩, hθ⟩
  · rintro ⟨_, ⟨w, v, a, b, hw, hv, rfl⟩, hθ⟩
    exact ⟨w, v, a, b, hw, hv, hθ⟩

end MathEconLib.Examples.Econometrics.SyntheticDiD
