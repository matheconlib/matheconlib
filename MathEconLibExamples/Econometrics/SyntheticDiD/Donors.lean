/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.Basic
public import MathEconLibExamples.Econometrics.SyntheticDiD.Fit

/-!
# Fit donors while holding the comparison dates fixed

The time weights are inputs. The unit optimization uses only the pre block
and accepts zeros in the simplex. This module can be used without a time
optimizer, a causal model, or any distributional assumptions on the data.

See Arkhangelsky et al. (2021), [equation (2.1)](https://doi.org/10.1257/aer.20190159).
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

omit [Fintype A] in
/-- A change confined to treated post outcomes cannot change the unit fit. -/
theorem unitFit_treatment (Y : Panel C I B A) (τ : I → A → ℝ) (r a : ℝ) :
    unitFit ν (Y + treatment τ) r ω a ↔ unitFit ν Y r ω a := by
  simp only [unitFit, Pi.add_apply, treatment, add_zero]

/-- Attainable contrasts at supplied pre weights, retaining every optimal donor fit. -/
def donorEstimates (ν : FinDist I) (l : FinDist B) (π : FinDist A)
    (Y : Panel C I B A) (r : ℝ) : Set ℝ :=
  {θ | ∃ (w : FinDist C) (a : ℝ), unitFit ν Y r w a ∧ contrast w ν l π Y = θ}

/-- A nonempty donor population suffices when a time distribution is supplied. -/
theorem donorEstimates_nonempty [Nonempty C] (Y : Panel C I B A) (r : ℝ) :
    (donorEstimates ν l π Y r).Nonempty := by
  have : Nonempty B := ⟨l.exists_pmf_pos.choose⟩
  obtain ⟨w, a, hw⟩ := exists_fit (fun (c : C) (b : B) ↦ Y (.inl c) (.inl b))
    (fun b ↦ ν.expect (fun i ↦ Y (.inr i) (.inl b))) r
  exact ⟨_, w, a, hw, rfl⟩

/-- Positive donor ridge suffices for uniqueness at any supplied time weights. -/
theorem donorEstimates_unique (Y : Panel C I B A) {r : ℝ} (hr : 0 < r) :
    (donorEstimates ν l π Y r).Subsingleton := by
  rintro _ ⟨w, a, hw, rfl⟩ _ ⟨w', a', hw', rfl⟩
  rw [IsFit.weights_unique _ _ hr hw hw']

/-- A treated follow-up shift translates the full set for fixed pre weights. -/
theorem donorEstimates_treatment (Y : Panel C I B A) (τ : I → A → ℝ) (r : ℝ) :
    donorEstimates ν l π (Y + treatment τ) r =
      (fun x ↦ x + ν.expect (fun i ↦ π.expect (τ i))) '' donorEstimates ν l π Y r := by
  ext θ
  simp only [donorEstimates, Set.mem_ofPred_eq, unitFit_treatment,
    contrast_add, contrast_treatment, Set.mem_image]
  constructor
  · rintro ⟨w, a, hw, hθ⟩
    exact ⟨_, ⟨w, a, hw, rfl⟩, hθ⟩
  · rintro ⟨_, ⟨w, a, hw, rfl⟩, hθ⟩
    exact ⟨w, a, hw, hθ⟩

end MathEconLib.Examples.Econometrics.SyntheticDiD
