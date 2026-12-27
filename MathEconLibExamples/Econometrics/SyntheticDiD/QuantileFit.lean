/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.Fit
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Distributional synthetic control on a finite rank grid

The no-intercept quantile least-squares objective of Gunsilius (2023),
*Distributional Synthetic Controls*, https://doi.org/10.3982/ECTA18260,
with arbitrary probability masses on a finite rank grid. Pairing each scaled
regression row with its negative reduces this objective to the existing
synthetic DiD simplex solver with zero ridge. This finite-grid optimization
result imposes no causal identification or approximation guarantee.
-/

@[expose] public section

open BigOperators MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile

variable {C K : Type*} [Fintype C] [Fintype K]

/-- Weighted squared quantile error, with no intercept and simplex donor weights. -/
noncomputable def loss (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    (w : FinDist C) : ℝ :=
  ∑ k, μ.pmf k * (w.expect (fun i ↦ x i k) - y k)^2

/-- Global optimality of the no-intercept quantile fit. -/
def IsFit (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    (w : FinDist C) : Prop :=
  ∀ v : FinDist C, loss μ x y w ≤ loss μ x y v

/-- Positive and negative predictor rows, scaled by square-root rank masses. -/
noncomputable def pairedX (μ : FinDist K) (x : C → K → ℝ) : C → K ⊕ K → ℝ :=
  fun i ↦ Sum.elim (fun k ↦ Real.sqrt (μ.pmf k) * x i k)
    (fun k ↦ -(Real.sqrt (μ.pmf k) * x i k))

/-- Positive and negative target rows with the same rank scaling. -/
noncomputable def pairedY (μ : FinDist K) (y : K → ℝ) : K ⊕ K → ℝ :=
  Sum.elim (fun k ↦ Real.sqrt (μ.pmf k) * y k)
    (fun k ↦ -(Real.sqrt (μ.pmf k) * y k))

/-- Pairing cancels the intercept cross terms and preserves the weighted loss. -/
theorem paired_loss_eq (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    (w : FinDist C) (a : ℝ) :
    SyntheticDiD.loss (pairedX μ x) (pairedY μ y) 0 w a =
      2 * loss μ x y w + 2 * (Fintype.card K : ℝ) * a^2 := by
  have hpos (k : K) : w.expect (fun i ↦ Real.sqrt (μ.pmf k) * x i k) =
      Real.sqrt (μ.pmf k) * w.expect (fun i ↦ x i k) := by
    simp only [FinDist.expect_eq_sum, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hneg (k : K) : w.expect (fun i ↦ -(Real.sqrt (μ.pmf k) * x i k)) =
      -(Real.sqrt (μ.pmf k) * w.expect (fun i ↦ x i k)) := by
    calc
      _ = -w.expect (fun i ↦ Real.sqrt (μ.pmf k) * x i k) := by
        simp only [FinDist.expect_eq_sum, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]
      _ = _ := congrArg Neg.neg (hpos k)
  have hp (k : K) :
      (a + Real.sqrt (μ.pmf k) * w.expect (fun i ↦ x i k) -
        Real.sqrt (μ.pmf k) * y k)^2 +
      (a + -(Real.sqrt (μ.pmf k) * w.expect (fun i ↦ x i k)) -
        -(Real.sqrt (μ.pmf k) * y k))^2 =
      2 * (μ.pmf k * (w.expect (fun i ↦ x i k) - y k)^2) + 2 * a^2 := by
    nlinarith [Real.sq_sqrt (μ.nonneg k)]
  simp only [SyntheticDiD.loss, pairedX, pairedY, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, hpos, hneg, zero_mul, add_zero]
  rw [← Finset.sum_add_distrib]
  simp only [hp, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, loss]
  ring

/-- Quantile optimality is exactly paired-row SDID optimality at intercept zero. -/
theorem isFit_iff_paired_isFit (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    (w : FinDist C) :
    IsFit μ x y w ↔ SyntheticDiD.IsFit (pairedX μ x) (pairedY μ y) 0 w 0 := by
  constructor
  · intro h v b
    rw [paired_loss_eq, paired_loss_eq]
    have hv := h v
    have hn : 0 ≤ 2 * (Fintype.card K : ℝ) * b^2 :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg _)
    nlinarith
  · intro h v
    have hv := h v 0
    rw [paired_loss_eq, paired_loss_eq] at hv
    nlinarith

/-- Every optimum of the paired problem has zero intercept on nonempty ranks. -/
theorem paired_isFit_intercept_eq_zero [Nonempty K]
    (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    {w : FinDist C} {a : ℝ}
    (h : SyntheticDiD.IsFit (pairedX μ x) (pairedY μ y) 0 w a) : a = 0 := by
  have ha := h w 0
  rw [paired_loss_eq, paired_loss_eq] at ha
  have hn : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hz : a^2 = 0 := by nlinarith [sq_nonneg a]
  exact sq_eq_zero_iff.mp hz

/-- A finite-grid quantile fit exists, using the existing intercept solver. -/
theorem exists_fit [Nonempty C] [Nonempty K]
    (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ) :
    ∃ w : FinDist C, IsFit μ x y w := by
  obtain ⟨w, a, ha⟩ := SyntheticDiD.exists_fit (pairedX μ x) (pairedY μ y) 0
  have hz := paired_isFit_intercept_eq_zero μ x y ha
  subst a
  exact ⟨w, (isFit_iff_paired_isFit μ x y w).mpr ha⟩

end MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile
