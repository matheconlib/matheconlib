/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.Identification
import Mathlib.Tactic.Linarith

/-!
# One common effect across synthetic DiD donor pools

Different donor pools retain the same treated units, dates and outcome panel.
The sensitivity restriction must hold for every fit in every pool under one
common untreated full panel. A constant treatment shift proves sharpness.
Arbitrary donor maps allow overlapping pools; injectivity is not required.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.SyntheticDiD

open MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity

/-- Retain all treated rows and select donor rows through an arbitrary map. -/
def restrictDonors {C D I B A : Type*} (e : D → C) (Y : Panel C I B A) : Panel D I B A
  | .inl d, t => Y (.inl (e d)) t
  | .inr i, t => Y (.inr i) t

theorem restrictDonors_treatment {C D I B A : Type*} (e : D → C)
    (Z : Panel C I B A) (τ : I → A → ℝ) :
    restrictDonors e (Z + treatment τ) = restrictDonors e Z + treatment τ := by
  funext i t
  cases i <;> cases t <;> rfl

variable {K C I B A : Type*} {D : K → Type*}
variable [Fintype I] [Fintype B] [Fintype A] [∀ k, Fintype (D k)]
variable (e : ∀ k, D k → C) (ν : FinDist I) (π : FinDist A)
variable (Y : Panel C I B A) (r s : K → ℝ)

/-- Effects rationalized by one common full untreated panel, with all fits valid in every pool. -/
def donorPoolEffects (δ : K → ℝ) : Set ℝ :=
  {θ | ∃ (Z : Panel C I B A) (τ : I → A → ℝ),
    Y = Z + treatment τ ∧ ν.expect (fun i ↦ π.expect (τ i)) = θ ∧
      ∀ k, everyFit (δ k) (estimates ν π (restrictDonors (e k) Z) (r k) (s k))}

/-- Every donor-pool restriction is imposed on the same full untreated panel. -/
def poolRule (δ : K → ℝ) : BlockRule C I B A where
  treated := ν
  post := π
  accepts Z := ∀ k, everyFit (δ k) (estimates ν π (restrictDonors (e k) Z) (r k) (s k))

/-- Donor-pool effects are exactly the shared model's ATT identified set. -/
theorem identify_pool_att (δ : K → ℝ) :
    identify (poolRule e ν π r s δ) (Effect.att (postMean ν π Y)) Y =
      donorPoolEffects e ν π Y r s δ := by
  ext θ
  exact mem_block_att_iff (poolRule e ν π r s δ) Y θ

/-- Sharp observable characterization; every admissible effect has a common-world witness. -/
theorem mem_donorPoolEffects_iff (δ : K → ℝ) (θ : ℝ) :
    θ ∈ donorPoolEffects e ν π Y r s δ ↔
      ∀ k, ∀ x ∈ estimates ν π (restrictDonors (e k) Y) (r k) (s k),
        |x - θ| ≤ δ k := by
  constructor
  · rintro ⟨Z, τ, hobs, hmean, hbound⟩ k x hx
    rw [hobs, restrictDonors_treatment, estimates_treatment] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    rw [hmean, add_sub_cancel_right]
    exact hbound k z hz
  · intro h
    let τ : I → A → ℝ := fun _ _ ↦ θ
    let Z : Panel C I B A := Y - treatment τ
    have hobs : Z + treatment τ = Y := sub_add_cancel _ _
    have hmean : ν.expect (fun i ↦ π.expect (τ i)) = θ := by
      simp only [τ, FinDist.expect_const]
    refine ⟨Z, τ, hobs.symm, hmean, ?_⟩
    intro k z hz
    have hx : z + θ ∈ estimates ν π (restrictDonors (e k) Y) (r k) (s k) := by
      rw [← hobs, restrictDonors_treatment, estimates_treatment, hmean]
      exact ⟨z, hz, rfl⟩
    simpa only [add_sub_cancel_right] using h k (z + θ) hx

/-- The union retains every optimizer output from every donor pool. -/
def pooledEstimates : Set ℝ :=
  {x | ∃ k, x ∈ estimates ν π (restrictDonors (e k) Y) (r k) (s k)}

/-- Under a common drift bound, the extreme outputs across all pools determine the sharp set. -/
theorem donorPoolEffects_eq_Icc (δ lo hi : ℝ)
    (lower : IsLeast (pooledEstimates e ν π Y r s) lo)
    (upper : IsGreatest (pooledEstimates e ν π Y r s) hi) :
    donorPoolEffects e ν π Y r s (fun _ ↦ δ) = Set.Icc (hi - δ) (lo + δ) := by
  rw [← set_commonRadius_eq_Icc (pooledEstimates e ν π Y r s) δ lo hi lower upper]
  ext θ
  rw [mem_donorPoolEffects_iff]
  change (∀ k, ∀ x ∈ estimates ν π (restrictDonors (e k) Y) (r k) (s k),
    |x - θ| ≤ δ) ↔ ∀ x, (∃ k, x ∈ estimates ν π (restrictDonors (e k) Y) (r k) (s k)) →
      |x - θ| ≤ δ
  constructor
  · rintro h x ⟨k, hx⟩
    exact h k x hx
  · intro h k x hx
    exact h x ⟨k, hx⟩

/-- The smallest common tolerance is half the spread across all fits and donor pools. -/
theorem donorPools_compatible_iff (δ lo hi : ℝ)
    (lower : IsLeast (pooledEstimates e ν π Y r s) lo)
    (upper : IsGreatest (pooledEstimates e ν π Y r s) hi) :
    (donorPoolEffects e ν π Y r s (fun _ ↦ δ)).Nonempty ↔ (hi - lo) / 2 ≤ δ := by
  rw [donorPoolEffects_eq_Icc e ν π Y r s δ lo hi lower upper, Set.nonempty_Icc]
  constructor <;> intro h <;> linarith

end MathEconLib.Examples.Econometrics.SyntheticDiD
