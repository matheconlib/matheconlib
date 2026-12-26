/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Ring

/-!
# The four cells of synthetic difference in differences

A balanced panel has a common treatment date. Controls and treated units need not
have equal weights within their groups. Each side of each comparison has mass one.
Uniform weights on treated rows and post dates give the usual block target.

Arkhangelsky, Athey, Hirshberg, Imbens and Wager (2021),
[Synthetic Difference in Differences](https://doi.org/10.1257/aer.20190159),
sections 1 and 2. These identities are deterministic and allow weights fitted on
the same data. They alone make no claim of unbiasedness or consistency.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.SyntheticDiD

/-- Rows are controls or treated units. Columns are pre or post dates. -/
abbrev Panel (C I B A : Type*) := (C ⊕ I) → (B ⊕ A) → ℝ

variable {C I B A : Type*} [Fintype C] [Fintype I] [Fintype B] [Fintype A]
variable (ω : FinDist C) (ν : FinDist I) (l : FinDist B) (π : FinDist A)

/-- The weighted treated change minus the weighted control change. -/
noncomputable def contrast (Y : Panel C I B A) : ℝ :=
  (ν.expect (fun i ↦ π.expect (fun a ↦ Y (.inr i) (.inr a))) -
   ν.expect (fun i ↦ l.expect (fun b ↦ Y (.inr i) (.inl b)))) -
  (ω.expect (fun c ↦ π.expect (fun a ↦ Y (.inl c) (.inr a))) -
   ω.expect (fun c ↦ l.expect (fun b ↦ Y (.inl c) (.inl b))))

/-- A unit effect plus a common time effect. -/
noncomputable def additive (u : C ⊕ I → ℝ) (v : B ⊕ A → ℝ) : Panel C I B A :=
  fun i t ↦ u i + v t

/-- Treatment is confined to the treated post block. -/
noncomputable def treatment (τ : I → A → ℝ) : Panel C I B A
  | .inr i, .inr a => τ i a
  | _, _ => 0

lemma expect_add' (w : FinDist C) (f g : C → ℝ) :
    w.expect (fun i ↦ f i + g i) = w.expect f + w.expect g :=
  w.expect_add f g

lemma expect_sub' (w : FinDist C) (f g : C → ℝ) :
    w.expect (fun i ↦ f i - g i) = w.expect f - w.expect g :=
  w.expect_sub f g

theorem contrast_add (Y Z : Panel C I B A) :
    contrast ω ν l π (Y + Z) = contrast ω ν l π Y + contrast ω ν l π Z := by
  simp only [contrast, Pi.add_apply, expect_add']
  ring

theorem contrast_sub (Y Z : Panel C I B A) :
    contrast ω ν l π (Y - Z) = contrast ω ν l π Y - contrast ω ν l π Z := by
  simp only [contrast, Pi.sub_apply, expect_sub']
  ring

/-- Every additive unit and time component cancels. -/
theorem contrast_additive (u : C ⊕ I → ℝ) (v : B ⊕ A → ℝ) :
    contrast ω ν l π (additive u v) = 0 := by
  simp only [contrast, additive, expect_add', FinDist.expect_const]
  ring

theorem contrast_treatment (τ : I → A → ℝ) :
    contrast ω ν l π (treatment τ) = ν.expect (fun i ↦ π.expect (τ i)) := by
  simp [contrast, treatment, FinDist.expect_const]

theorem contrast_const_treatment (t : ℝ) :
    contrast ω ν l π (treatment (fun _ _ ↦ t)) = t := by
  rw [contrast_treatment]
  simp only [FinDist.expect_const]

/-- The discrepancy from the target effect is exactly the untreated contrast.
The observation equation encodes consistency, untreated donors and no anticipation. -/
theorem error_eq (Y Y₀ : Panel C I B A) (τ : I → A → ℝ) (h : Y = Y₀ + treatment τ) :
    contrast ω ν l π Y - ν.expect (fun i ↦ π.expect (τ i)) = contrast ω ν l π Y₀ := by
  rw [h, contrast_add, contrast_treatment, add_sub_cancel_right]

/-- For the supplied weights, zero untreated contrast is necessary and sufficient. -/
theorem recovers_iff (Y Y₀ : Panel C I B A) (τ : I → A → ℝ) (h : Y = Y₀ + treatment τ) :
    contrast ω ν l π Y = ν.expect (fun i ↦ π.expect (τ i)) ↔ contrast ω ν l π Y₀ = 0 := by
  rw [← error_eq ω ν l π Y Y₀ τ h, sub_eq_zero]

end MathEconLib.Examples.Econometrics.SyntheticDiD
