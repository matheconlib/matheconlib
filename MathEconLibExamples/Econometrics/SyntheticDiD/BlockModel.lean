/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.Basic
public import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityDispatch

/-!
# Shared untreated-panel model for block DiD targets

A rule restricts one full untreated panel. A world pairs that panel with effects
on the treated post block. Alternative estimator and donor-pool restrictions
specialize the same observation map and weighted ATT target.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.SyntheticDiD

open MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity

variable {C I B A : Type*} [Fintype I] [Fintype A]

/-- Weighted treated follow-up mean. -/
noncomputable def postMean (ν : FinDist I) (π : FinDist A) (Y : Panel C I B A) : ℝ :=
  ν.expect (fun i ↦ π.expect (fun a ↦ Y (.inr i) (.inr a)))

/-- Weighted ATT weights and a restriction on one full untreated panel. -/
structure BlockRule (C I B A : Type*) [Fintype I] [Fintype A] where
  treated : FinDist I
  post : FinDist A
  accepts : Panel C I B A → Prop

/-- All block rules share the same untreated-panel and treatment-effect world. -/
noncomputable instance blockMeanModel :
    MeanModel (BlockRule C I B A) (Panel C I B A) (Panel C I B A × (I → A → ℝ)) where
  admissible rule := {w | rule.accepts w.1}
  observe _ w := w.1 + treatment w.2
  untreated rule w := postMean rule.treated rule.post w.1

noncomputable instance blockTreatedMean :
    TreatedMean (BlockRule C I B A) (Panel C I B A) where
  post rule := postMean rule.treated rule.post

/-- Treatment shifts the follow-up mean by its weighted average. -/
theorem postMean_treatment (ν : FinDist I) (π : FinDist A) (Y : Panel C I B A)
    (τ : I → A → ℝ) :
    postMean ν π (Y + treatment τ) =
      postMean ν π Y + ν.expect (fun i ↦ π.expect (τ i)) := by
  simp only [postMean, Pi.add_apply, treatment, expect_add']

/-- ATT membership is witnessed by one compatible untreated panel and schedule. -/
theorem mem_block_att_iff (rule : BlockRule C I B A) (Y : Panel C I B A) (θ : ℝ) :
    θ ∈ identify rule Effect.att Y ↔
      ∃ (Z : Panel C I B A) (τ : I → A → ℝ),
        Y = Z + treatment τ ∧ rule.treated.expect (fun i ↦ rule.post.expect (τ i)) = θ ∧
          rule.accepts Z := by
  unfold identify
  rw [MathEconLib.Identification.mem_identifiedSet]
  change (∃ w : Panel C I B A × (I → A → ℝ), rule.accepts w.1 ∧
    w.1 + treatment w.2 = Y ∧
      postMean rule.treated rule.post Y - postMean rule.treated rule.post w.1 = θ) ↔ _
  constructor
  · rintro ⟨⟨Z, τ⟩, hZ, hobs, hθ⟩
    refine ⟨Z, τ, hobs.symm, ?_, hZ⟩
    rw [← hobs, postMean_treatment, add_sub_cancel_left] at hθ
    exact hθ
  · rintro ⟨Z, τ, hobs, hθ, hZ⟩
    refine ⟨(Z, τ), hZ, hobs.symm, ?_⟩
    rw [hobs, postMean_treatment, add_sub_cancel_left]
    exact hθ

end MathEconLib.Examples.Econometrics.SyntheticDiD
