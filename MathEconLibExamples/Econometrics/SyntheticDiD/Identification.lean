/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.Estimator
public import MathEconLibExamples.Econometrics.SyntheticDiD.BlockModel
public import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityBand
import Mathlib.Tactic.Linarith

/-!
# Causal sensitivity when synthetic DiD fits are tied

An estimate is an optimizer output. An identified effect is a causal target attained
by a compatible untreated panel and treatment schedule. Here the researcher bounds
untreated drift either for some optimal weights or for every optimal choice.
These are different substantive assumptions, even with identical data and loss.

This is a deterministic sensitivity extension of the block estimator of Arkhangelsky,
Athey, Hirshberg, Imbens and Wager (2021),
[Synthetic Difference in Differences](https://doi.org/10.1257/aer.20190159).
Outcomes and heterogeneous effects can be any real numbers. No sampling statement
or empirical justification for the bound follows from the algebra.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.SyntheticDiD

open MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity

variable {C I B A : Type*} [Fintype C] [Fintype I] [Fintype B] [Fintype A]

/-- Conditions on all optimal untreated contrasts, with the two penalties fixed. -/
structure DriftRule (C I B A : Type*) [Fintype I] [Fintype A] where
  treated : FinDist I
  post : FinDist A
  unitPenalty : ℝ
  timePenalty : ℝ
  accepts : Set ℝ → Prop

/-- Interpret optimizer restrictions as a rule on the shared full untreated panel. -/
def DriftRule.toBlockRule (d : DriftRule C I B A) : BlockRule C I B A where
  treated := d.treated
  post := d.post
  accepts Z := d.accepts (estimates d.treated d.post Z d.unitPenalty d.timePenalty)

/-- Drift restrictions use the shared block observation map and ATT target. -/
noncomputable instance syntheticMeanModel :
    MeanModel (DriftRule C I B A) (Panel C I B A) (Panel C I B A × (I → A → ℝ)) where
  admissible d := DiDModel.admissible d.toBlockRule
  observe d := DiDModel.observe d.toBlockRule
  untreated d := MeanModel.untreated d.toBlockRule

noncomputable instance syntheticTreatedMean :
    TreatedMean (DriftRule C I B A) (Panel C I B A) where
  post d := TreatedMean.post d.toBlockRule

variable (ν : FinDist I) (π : FinDist A) (Y : Panel C I B A) (r s : ℝ)

/-- Ask the same ATT question as in the multi-control sensitivity API. -/
noncomputable def effects (accepts : Set ℝ → Prop) : Set ℝ :=
  identify (⟨ν, π, r, s, accepts⟩ : DriftRule C I B A) Effect.att Y

/-- Sharp characterization. Translate the full observable estimate set by the
candidate effect. For sufficiency, assign that effect to every treated post cell. -/
theorem mem_effects_iff (accepts : Set ℝ → Prop) (θ : ℝ) :
    θ ∈ effects ν π Y r s accepts ↔
      accepts ((fun x ↦ x - θ) '' estimates ν π Y r s) := by
  unfold effects identify
  rw [MathEconLib.Identification.mem_identifiedSet]
  change (∃ w : Panel C I B A × (I → A → ℝ), accepts (estimates ν π w.1 r s) ∧
      w.1 + treatment w.2 = Y ∧ postMean ν π Y - postMean ν π w.1 = θ) ↔ _
  constructor
  · rintro ⟨⟨Z, τ⟩, hZ, rfl, rfl⟩
    simp only [postMean_treatment, add_sub_cancel_left, estimates_treatment,
      Set.image_image, add_sub_cancel_right, Set.image_id']
    exact hZ
  · intro h
    let τ : I → A → ℝ := fun _ _ ↦ θ
    let Z := Y - treatment (C := C) (B := B) τ
    have hobs : Z + treatment τ = Y := sub_add_cancel _ _
    refine ⟨(Z, τ), ?_, hobs, ?_⟩
    · rw [← hobs, estimates_treatment, Set.image_image] at h
      simp only [τ, FinDist.expect_const, add_sub_cancel_right, Set.image_id'] at h
      exact h
    · change postMean ν π Y - postMean ν π Z = θ
      rw [← hobs, postMean_treatment]
      simp only [τ, FinDist.expect_const, add_sub_cancel_left]

/-- The drift is bounded for at least one global solution. -/
def someFit (δ : ℝ) (D : Set ℝ) : Prop := ∃ x ∈ D, |x| ≤ δ

/-- The drift bound must survive any choice between global solutions. -/
def everyFit (δ : ℝ) (D : Set ℝ) : Prop := ∀ x ∈ D, |x| ≤ δ

theorem mem_someFit_iff (δ θ : ℝ) :
    θ ∈ effects ν π Y r s (someFit δ) ↔ ∃ x ∈ estimates ν π Y r s, |x - θ| ≤ δ := by
  rw [mem_effects_iff]
  simp [someFit]

theorem mem_everyFit_iff (δ θ : ℝ) :
    θ ∈ effects ν π Y r s (everyFit δ) ↔ ∀ x ∈ estimates ν π Y r s, |x - θ| ≤ δ := by
  rw [mem_effects_iff]
  simp [everyFit]

/-- Positive penalties leave no scope for the choice of optimizer to matter. -/
theorem effects_eq_of_positive [Nonempty C] [Nonempty B] (hr : 0 < r) (hs : 0 < s) (δ : ℝ) :
    effects ν π Y r s (someFit δ) = effects ν π Y r s (everyFit δ) := by
  ext θ
  rw [mem_someFit_iff, mem_everyFit_iff]
  constructor
  · rintro ⟨x, hx, h⟩ y hy
    rw [estimates_unique ν π Y hr hs hy hx]
    exact h
  · intro h
    obtain ⟨x, hx⟩ := estimates_nonempty ν π Y r s
    exact ⟨x, hx, h x hx⟩

/-- A common absolute-deviation bound on any set depends only on its attained extrema. -/
theorem set_commonRadius_eq_Icc (S : Set ℝ) (δ lo hi : ℝ)
    (lower : IsLeast S lo) (upper : IsGreatest S hi) :
    {θ : ℝ | ∀ x ∈ S, |x - θ| ≤ δ} = Set.Icc (hi - δ) (lo + δ) := by
  have h := commonRadius_band_eq_Icc_of_extrema (fun x : S ↦ (x : ℝ)) δ
    ⟨lo, lower.1⟩ ⟨hi, upper.1⟩ (fun x ↦ lower.2 x.2) (fun x ↦ upper.2 x.2)
  simpa only [band, Set.ofPred_forall, Subtype.forall] using h

/-- If the attainable estimates have extrema, robustness to all fits needs only
the two endpoint checks. This result allows a disconnected set of estimates. -/
theorem effects_everyFit_eq (δ lo hi : ℝ)
    (lower : IsLeast (estimates ν π Y r s) lo) (upper : IsGreatest (estimates ν π Y r s) hi) :
    effects ν π Y r s (everyFit δ) = Set.Icc (hi - δ) (lo + δ) := by
  rw [← set_commonRadius_eq_Icc (estimates ν π Y r s) δ lo hi lower upper]
  ext θ
  exact mem_everyFit_iff ν π Y r s δ θ

/-- Observable lower bound on the common drift tolerance required for a
nonempty causal identified set when all optimizing choices must be valid. -/
theorem everyFit_compatible_iff (δ lo hi : ℝ)
    (lower : IsLeast (estimates ν π Y r s) lo) (upper : IsGreatest (estimates ν π Y r s) hi) :
    (effects ν π Y r s (everyFit δ)).Nonempty ↔ (hi - lo) / 2 ≤ δ := by
  rw [effects_everyFit_eq ν π Y r s δ lo hi lower upper, Set.nonempty_Icc]
  constructor <;> intro h <;> linarith

/-- With zero drift for some optimizer, each fitted number is attainable as an ATT. -/
theorem effects_someFit_zero :
    effects ν π Y r s (someFit 0) = estimates ν π Y r s := by
  ext θ
  rw [mem_someFit_iff]
  simp [abs_nonpos_iff, sub_eq_zero]

end MathEconLib.Examples.Econometrics.SyntheticDiD
