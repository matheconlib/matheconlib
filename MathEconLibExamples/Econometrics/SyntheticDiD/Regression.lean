/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted two-way fixed-effects regression

For one treated rectangular block, every minimizer of weighted least squares has
coefficient equal to the synthetic difference-in-differences contrast. The four
blocks use product probability weights. The argument compares the minimizer to
a feasible perturbation and does not assume differentiability conditions.

Reference: Arkhangelsky et al. (2021), *Synthetic Difference in Differences*.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.SyntheticDiD

open MathEconLib.Probability

private lemma regression_expect_mul {X : Type*} [Fintype X] (w : FinDist X)
    (s : ℝ) (f : X → ℝ) : w.expect (fun x ↦ s * f x) = s * w.expect f := by
  change w.expect (s • f) = s • w.expect f
  exact w.expect_smul s f

private lemma regression_expect_add {X : Type*} [Fintype X] (w : FinDist X)
    (f g : X → ℝ) : w.expect (fun x ↦ f x + g x) = w.expect f + w.expect g :=
  w.expect_add f g

private lemma regression_expect_square_shift {X : Type*} [Fintype X]
    (w : FinDist X) (f : X → ℝ) (s : ℝ) :
    w.expect (fun x ↦ (f x - s) ^ 2) =
      w.expect (fun x ↦ f x ^ 2) - 2 * s * w.expect f + s ^ 2 := by
  have he : (fun x ↦ (f x - s) ^ 2) =
      (fun x ↦ (f x ^ 2 - (2 * s) * f x) + s ^ 2) := by
    funext x
    ring
  rw [he, regression_expect_add, FinDist.expect_sub, regression_expect_mul,
    FinDist.expect_const]

/-- The average squared residual in a product-weighted block. -/
noncomputable def blockLoss {X T : Type*} [Fintype X] [Fintype T]
    (w : FinDist X) (q : FinDist T) (R : X → T → ℝ) : ℝ :=
  w.expect (fun x ↦ q.expect (fun t ↦ R x t ^ 2))

private lemma blockLoss_shift {X T : Type*} [Fintype X] [Fintype T]
    (w : FinDist X) (q : FinDist T) (R : X → T → ℝ) (s : ℝ) :
    blockLoss w q (fun x t ↦ R x t - s) = blockLoss w q R -
      2 * s * w.expect (fun x ↦ q.expect (R x)) + s ^ 2 := by
  unfold blockLoss
  simp_rw [regression_expect_square_shift]
  rw [regression_expect_add, FinDist.expect_sub, regression_expect_mul,
    FinDist.expect_const]

variable {C I B A : Type*} [Fintype C] [Fintype I] [Fintype B] [Fintype A]

/-- Residual from unit and date effects and a constant treatment coefficient. -/
noncomputable def regressionResidual (Y : Panel C I B A)
    (u : C ⊕ I → ℝ) (v : B ⊕ A → ℝ) (β : ℝ) : Panel C I B A :=
  Y - (additive u v + treatment (fun _ _ ↦ β))

/-- Weighted least squares, with product weights and mass one in each block. -/
noncomputable def regressionLoss (ω : FinDist C) (ν : FinDist I)
    (l : FinDist B) (π : FinDist A) (Y : Panel C I B A)
    (u : C ⊕ I → ℝ) (v : B ⊕ A → ℝ) (β : ℝ) : ℝ :=
  let R := regressionResidual Y u v β
  blockLoss ω l (fun c b ↦ R (.inl c) (.inl b)) +
  blockLoss ω π (fun c a ↦ R (.inl c) (.inr a)) +
  blockLoss ν l (fun i b ↦ R (.inr i) (.inl b)) +
  blockLoss ν π (fun i a ↦ R (.inr i) (.inr a))

/-- Global minimization over all unit effects, date effects and coefficients. -/
def IsRegressionMinimizer (ω : FinDist C) (ν : FinDist I)
    (l : FinDist B) (π : FinDist A) (Y : Panel C I B A)
    (u : C ⊕ I → ℝ) (v : B ⊕ A → ℝ) (β : ℝ) : Prop :=
  ∀ u' v' β', regressionLoss ω ν l π Y u v β ≤
    regressionLoss ω ν l π Y u' v' β'

private def shiftUnit (u : C ⊕ I → ℝ) (s : ℝ) : C ⊕ I → ℝ :=
  Sum.elim (fun c ↦ u (.inl c) + s) (fun i ↦ u (.inr i) - s)

private def shiftDate (v : B ⊕ A → ℝ) (s : ℝ) : B ⊕ A → ℝ :=
  Sum.elim (fun b ↦ v (.inl b)) (fun a ↦ v (.inr a) - 2 * s)

omit [Fintype C] [Fintype I] [Fintype B] [Fintype A] in
private lemma residual_shift (Y : Panel C I B A)
    (u : C ⊕ I → ℝ) (v : B ⊕ A → ℝ) (β s : ℝ) (i : C ⊕ I) (t : B ⊕ A) :
    regressionResidual Y (shiftUnit u s) (shiftDate v s) (β + 4 * s) i t =
      regressionResidual Y u v β i t -
        (match i, t with
         | .inl _, .inl _ => s
         | .inr _, .inr _ => s
         | _, _ => -s) := by
  cases i <;> cases t <;>
    simp only [regressionResidual, Pi.sub_apply, Pi.add_apply, additive,
      treatment, shiftUnit, shiftDate, Sum.elim_inl, Sum.elim_inr] <;> ring

private lemma regressionLoss_shift (ω : FinDist C) (ν : FinDist I)
    (l : FinDist B) (π : FinDist A) (Y : Panel C I B A)
    (u : C ⊕ I → ℝ) (v : B ⊕ A → ℝ) (β s : ℝ) :
    regressionLoss ω ν l π Y (shiftUnit u s) (shiftDate v s) (β + 4 * s) =
      regressionLoss ω ν l π Y u v β + 4 * s ^ 2 -
        2 * s * contrast ω ν l π (regressionResidual Y u v β) := by
  simp only [regressionLoss, residual_shift, blockLoss_shift, contrast]
  ring

/-- Every weighted two-way fixed-effects least-squares minimizer has the SDID
coefficient, even when individual weights vanish or fixed effects are nonunique. -/
theorem coefficient_eq_contrast (ω : FinDist C) (ν : FinDist I)
    (l : FinDist B) (π : FinDist A) (Y : Panel C I B A)
    (u : C ⊕ I → ℝ) (v : B ⊕ A → ℝ) (β : ℝ)
    (hmin : IsRegressionMinimizer ω ν l π Y u v β) :
    β = contrast ω ν l π Y := by
  let d := contrast ω ν l π (regressionResidual Y u v β)
  have h := hmin (shiftUnit u (d / 4)) (shiftDate v (d / 4)) (β + 4 * (d / 4))
  rw [regressionLoss_shift] at h
  have hd : d = 0 := by
    change regressionLoss ω ν l π Y u v β ≤
      regressionLoss ω ν l π Y u v β + 4 * (d / 4) ^ 2 - 2 * (d / 4) * d at h
    nlinarith [sq_nonneg d]
  have he : d = contrast ω ν l π Y - β := by
    dsimp [d, regressionResidual]
    rw [contrast_sub, contrast_add, contrast_additive, contrast_const_treatment]
    ring
  linarith

end MathEconLib.Examples.Econometrics.SyntheticDiD
