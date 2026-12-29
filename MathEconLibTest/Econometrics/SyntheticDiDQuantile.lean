/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLibExamples.Econometrics.SyntheticDiD.QuantileEstimator
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# A valid curve can cost more when it must also match the mean

Two rank cells carry probability 3/4 and 1/4. The treated distribution stays
at (1, 2). The donor moves from (0, 3) to (0, 1). Rankwise parallel changes
predict (1, 0), which crosses. The least uniform error is 1/2 for shape alone
and 3/4 when preserving the mean of the prediction.
-/

set_option linter.privateModule false
open MathEconLib.Probability MathEconLib.Examples.Econometrics.SyntheticDiD
open MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile

namespace MathEconLibTest.Econometrics.SyntheticDiDQuantile

noncomputable section

private def Q (k : Fin 2) : Panel Unit Unit Unit Unit
  | .inl _, .inl _ => ![0, 3] k
  | .inl _, .inr _ => ![0, 1] k
  | .inr _, _ => ![1, 2] k

private def w (_ : Unit) : FinDist Unit := FinDist.pure ()

private def μ : FinDist (Fin 2) :=
  ⟨![3/4, 1/4], by intro i; fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_succ]⟩

private theorem mean_eq (g : Fin 2 → ℝ) :
    μ.expect g = 3/4 * g 0 + 1/4 * g 1 := by
  rw [FinDist.expect, Fin.sum_univ_two]
  rfl

example (i t : Unit ⊕ Unit) : Monotone (fun k ↦ Q k i t) := by
  intro a b hab
  cases i <;> cases t <;> fin_cases a <;> fin_cases b <;> norm_num [Q] at *

private theorem pred (p : Unit) (k : Fin 2) :
    predictions w w Q p k = ![1, 0] k := by
  fin_cases k <;> norm_num [predictions, corrected, Q, w, FinDist.expect_pure]

example : ¬ Monotone (predictions w w Q ()) := by
  intro h
  have h01 := h (show (0 : Fin 2) ≤ 1 by decide)
  norm_num [pred] at h01

example : μ.expect (predictions w w Q ()) = 3/4 := by
  norm_num [mean_eq, pred]

example : contrast (w ()) (w ()) (w ()) (w ()) (averagePanel μ Q) = 1/2 := by
  rw [← contrast_average]
  norm_num [mean_eq, contrast, w, FinDist.expect_pure, Q]

private theorem accepts_pred (ε : ℝ) (g : Fin 2 → ℝ) :
    Accepts w w Q ε g ↔ Monotone g ∧ ∀ k, |g k - ![1, 0] k| ≤ ε := by
  simp [accepts_iff, UniformSelection, pred]

example : sharpError (predictions w w Q) = 1/2 := by
  apply le_antisymm
  · rw [← exists_completion_iff]
    refine ⟨fun _ ↦ 1/2, (accepts_pred _ _).mpr ⟨monotone_const, ?_⟩⟩
    intro k
    fin_cases k <;> norm_num
  · have h := (sharpError_le_iff (predictions w w Q) _).mp le_rfl 0 1 (by decide) () ()
    norm_num [pred] at h
    linarith

example : sharpMeanError (predictions w w Q) μ (3/4) = 3/4 := by
  apply le_antisymm
  · rw [← exists_completion_mean_iff]
    refine ⟨fun _ ↦ 3/4, (accepts_pred _ _).mpr ⟨monotone_const, ?_⟩, μ.expect_const _⟩
    intro k
    fin_cases k <;> norm_num
  · obtain ⟨g, hg, hm⟩ := (exists_completion_mean_iff w w Q μ (3/4) _).mpr le_rfl
    obtain ⟨hmon, herr⟩ := (accepts_pred _ _).mp hg
    have h1 := (abs_le.mp (herr 1)).2
    norm_num at h1
    rw [mean_eq] at hm
    linarith [hmon (show (0 : Fin 2) ≤ 1 by decide)]

/-- Even separately ordered predictions can disagree about the same missing curve. -/
private def pools (p k : Fin 2) : ℝ := 2 * (p.val : ℝ) + k.val

example (p : Fin 2) : Monotone (pools p) := by
  intro i j hij
  exact add_le_add_right (Nat.cast_le.mpr (show i.val ≤ j.val from hij)) _

example : sharpError pools = 1 := by
  apply le_antisymm
  · rw [sharpError_le_iff]
    intro i j hij p q
    have hp : (p.val : ℝ) ≤ 1 := by exact_mod_cast (show p.val ≤ 1 by omega)
    have hk : (i.val : ℝ) ≤ j.val := by exact_mod_cast (show i.val ≤ j.val from hij)
    unfold pools
    linarith [Nat.cast_nonneg (α := ℝ) q.val]
  · have h := (sharpError_le_iff pools _).mp le_rfl 0 0 le_rfl 1 0
    norm_num [pools] at h
    linarith

end

end MathEconLibTest.Econometrics.SyntheticDiDQuantile
