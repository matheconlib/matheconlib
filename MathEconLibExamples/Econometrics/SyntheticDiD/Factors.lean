/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.Basic
import Mathlib.Tactic.Linarith

/-!
# When do synthetic weights recover the effect?

For a finite interactive fixed-effects model, discrepancies on the unit and time
axes multiply, factor by factor. This is an exact deterministic decomposition.
It makes no distributional assumption on the remainder, and no claim that
fitting observed histories automatically balances the latent factors.

See Arkhangelsky, Athey, Hirshberg, Imbens and Wager (2021),
[Synthetic Difference in Differences](https://doi.org/10.1257/aer.20190159),
section 4, for a stochastic analysis of the low-rank model.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.SyntheticDiD

variable {C I B A : Type*} [Fintype C] [Fintype I] [Fintype B] [Fintype A]
variable (ω : FinDist C) (ν : FinDist I) (l : FinDist B) (π : FinDist A)

/-- Average treated loading less its synthetic control counterpart. -/
noncomputable def unitGap (u : C ⊕ I → ℝ) : ℝ :=
  ν.expect (fun i ↦ u (.inr i)) - ω.expect (fun c ↦ u (.inl c))

/-- Average post factor less its synthetic pre counterpart. -/
noncomputable def timeGap (v : B ⊕ A → ℝ) : ℝ :=
  π.expect (fun a ↦ v (.inr a)) - l.expect (fun b ↦ v (.inl b))

private lemma scalar_left (w : FinDist C) (k : ℝ) (f : C → ℝ) :
    w.expect (fun c ↦ k * f c) = k * w.expect f :=
  w.expect_smul k f

private lemma scalar_right (w : FinDist C) (f : C → ℝ) (k : ℝ) :
    w.expect (fun c ↦ f c * k) = w.expect f * k := by
  simp_rw [mul_comm _ k]
  exact scalar_left _ _ _

/-- For one interactive term the contrast factors into two signed imbalances. -/
theorem contrast_product (u : C ⊕ I → ℝ) (v : B ⊕ A → ℝ) :
    contrast ω ν l π (fun i t ↦ u i * v t) = unitGap ω ν u * timeGap l π v := by
  unfold contrast unitGap timeGap
  simp only [scalar_left, scalar_right]
  ring

variable {K : Type*} [Fintype K]

/-- The interactive component can have any finite number of factors. -/
noncomputable def interaction (u : K → C ⊕ I → ℝ) (v : K → B ⊕ A → ℝ) : Panel C I B A :=
  ∑ k, (fun i t ↦ u k i * v k t)

theorem contrast_interaction (u : K → C ⊕ I → ℝ) (v : K → B ⊕ A → ℝ) :
    contrast ω ν l π (interaction u v) =
      ∑ k, unitGap ω ν (u k) * timeGap l π (v k) := by
  classical
  unfold interaction
  induction (Finset.univ : Finset K) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, contrast, Pi.zero_apply, FinDist.expect_const, sub_zero]
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, contrast_add, ih, contrast_product]

/-- The error from each interactive term is a product, in addition to the
contrast in untreated disturbances. This also holds after fitting the weights. -/
theorem factor_error (Y E : Panel C I B A) (τ : I → A → ℝ)
    (α : C ⊕ I → ℝ) (β : B ⊕ A → ℝ) (u : K → C ⊕ I → ℝ) (v : K → B ⊕ A → ℝ)
    (h : Y = additive α β + interaction u v + E + treatment τ) :
    contrast ω ν l π Y - ν.expect (fun i ↦ π.expect (τ i)) =
      (∑ k, unitGap ω ν (u k) * timeGap l π (v k)) + contrast ω ν l π E := by
  rw [error_eq ω ν l π Y _ τ h, contrast_add, contrast_add, contrast_additive,
    zero_add, contrast_interaction]

/-- Different factors may be balanced on different axes. -/
theorem recovers_of_factor_balance (Y E : Panel C I B A) (τ : I → A → ℝ)
    (α : C ⊕ I → ℝ) (β : B ⊕ A → ℝ) (u : K → C ⊕ I → ℝ) (v : K → B ⊕ A → ℝ)
    (h : Y = additive α β + interaction u v + E + treatment τ)
    (balance : ∀ k, unitGap ω ν (u k) = 0 ∨ timeGap l π (v k) = 0)
    (noise : contrast ω ν l π E = 0) :
    contrast ω ν l π Y = ν.expect (fun i ↦ π.expect (τ i)) := by
  apply sub_eq_zero.mp
  rw [factor_error ω ν l π Y E τ α β u v h, noise, add_zero]
  exact Finset.sum_eq_zero fun k _ ↦ mul_eq_zero.mpr (balance k)

/-- Quantitative bound when the two imbalances and disturbance contrast are bounded. -/
theorem factor_error_le (Y E : Panel C I B A) (τ : I → A → ℝ)
    (α : C ⊕ I → ℝ) (β : B ⊕ A → ℝ) (u : K → C ⊕ I → ℝ) (v : K → B ⊕ A → ℝ)
    (h : Y = additive α β + interaction u v + E + treatment τ)
    (p q : K → ℝ) (ε : ℝ) (hu : ∀ k, |unitGap ω ν (u k)| ≤ p k)
    (hv : ∀ k, |timeGap l π (v k)| ≤ q k) (he : |contrast ω ν l π E| ≤ ε) :
    |contrast ω ν l π Y - ν.expect (fun i ↦ π.expect (τ i))| ≤
      (∑ k, p k * q k) + ε := by
  rw [factor_error ω ν l π Y E τ α β u v h]
  refine (abs_add_le _ _).trans (add_le_add ?_ he)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul (hu k) (hv k) (abs_nonneg _) ((abs_nonneg _).trans (hu k))

end MathEconLib.Examples.Econometrics.SyntheticDiD
