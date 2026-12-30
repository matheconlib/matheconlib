/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module
public import MathEconLib.Statistics.ProfiledLevelNLS
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Observed zeros change a level gravity estimate

Two countries have income 3 each, domestic trade kernel 1 and cross-border
kernel `b > 0`. The symmetric market-clearing table has domestic flow
`3 / (1 + b)` and foreign flow `3 * b / (1 + b)`. A common positive scale
multiplies the predictions in the loss; the underlying equilibrium flows still
clear income 3 in each country. For the illustrative directed
table `(3, 0; 2, 1)`, keeping the zero gives the unique least-squares pair
`(b, a) = (1/2, 1)`; deleting that cell gives `(1, 4/3)`.
The data are constructed, not an empirical estimate. This is a symmetric
specialization with level residuals and an observation scale; it does not
formalize the paper's general equilibrium existence or empirical results.

## References

James E. Anderson and Eric van Wincoop (2003), *Gravity with Gravitas: A
Solution to the Border Puzzle*, American Economic Review 93(1), 170–192.
[DOI: 10.1257/000282803321455214](https://doi.org/10.1257/000282803321455214).
Equations (12)–(13) motivate the gravity system; (21)–(22) estimate log
residuals, adapted here to levels so that observed zeros enter the loss.
-/
@[expose] public section
noncomputable section
namespace MathEconLib.Examples.Econometrics.GravityLevelNLS
open MathEconLib.Statistics.ProfiledLevelNLS

/-- Positive cross-border trade kernel. -/
abbrev Border := {b : ℝ // 0 < b}

/-- Domestic equilibrium flow at a given border factor. -/
def domestic (b : Border) : ℝ := 3 / (1 + b.val)
/-- Cross-border equilibrium flow at a given border factor. -/
def foreign (b : Border) : ℝ := 3 * b.val / (1 + b.val)

/-- Both rows and columns of the symmetric flow matrix clear income 3. -/
theorem market_clearing (b : Border) : domestic b + foreign b = 3 := by
  have h : 1 + b.val ≠ 0 := ne_of_gt (by linarith [b.property])
  unfold domestic foreign
  field_simp

/-- The powered multilateral-resistance product is `(1+b)/2`; income
shares are one half and the gravity income factor is `3*3/6`. -/
theorem gravity_equations (b : Border) :
    domestic b = (3 * 3 / 6) * 1 / ((1 + b.val) / 2) ∧
    foreign b = (3 * 3 / 6) * b.val / ((1 + b.val) / 2) := by
  unfold domestic foreign
  constructor <;> field_simp <;> ring

/-- Constructed directed trade table, including the observed zero in cell 1. -/
def data : Fin 4 → ℝ := ![3, 0, 2, 1]
/-- Symmetric equilibrium flows for the four directed cells. -/
def shape (b : Border) : Fin 4 → ℝ := ![domestic b, foreign b, foreign b, domestic b]

/-- Deleting exactly the zero cell, leaving the other observations unchanged. -/
def retained : Fin 3 → Fin 4 := ![0, 2, 3]
/-- Observations on the three retained cells. -/
def positiveData (i : Fin 3) : ℝ := data (retained i)
/-- Equilibrium predictions on the same three retained cells. -/
def positiveShape (b : Border) (i : Fin 3) : ℝ := shape b (retained i)

/-- Candidate border factor for the full four-cell sample. -/
def withZero : Border := ⟨1 / 2, by norm_num⟩
/-- Candidate border factor after deleting the observed zero. -/
def withoutZero : Border := ⟨1, by norm_num⟩

theorem shape_pos (b : Border) (i : Fin 4) : 0 < shape b i := by
  have hd : 0 < domestic b := div_pos (by norm_num) (by linarith [b.property])
  have hf : 0 < foreign b := div_pos (mul_pos (by norm_num) b.property)
    (by linarith [b.property])
  fin_cases i <;> simp [shape, hd, hf]

theorem norm_pos (b : Border) : 0 < levelShapeNormSq shape b :=
  levelShapeNormSq_pos shape b (shape_pos b)

theorem dot_pos (b : Border) : 0 < levelDataShapeDot data shape b := by
  apply levelDataShapeDot_pos_of_nonneg data shape b
  · intro i; fin_cases i <;> norm_num [data]
  · exact shape_pos b
  · exact ⟨0, by norm_num [data]⟩

theorem positive_norm_pos (b : Border) : 0 < levelShapeNormSq positiveShape b :=
  levelShapeNormSq_pos positiveShape b (fun i => shape_pos b (retained i))

theorem positive_dot_pos (b : Border) :
    0 < levelDataShapeDot positiveData positiveShape b := by
  apply levelDataShapeDot_pos_of_nonneg positiveData positiveShape b
  · intro i; fin_cases i <;> norm_num [positiveData, retained, data]
  · exact fun i => shape_pos b (retained i)
  · exact ⟨0, by norm_num [positiveData, retained, data]⟩

/-- A closed profile exposes the strict identifying square. -/
theorem profile_formula (b : Border) :
    profiledLevelRSS data shape b = 4 + 2 * (2 * b.val - 1)^2 / (1 + b.val^2) := by
  have h : 1 + b.val ≠ 0 := ne_of_gt (by linarith [b.property])
  have hq : 1 + b.val^2 ≠ 0 := ne_of_gt (by positivity)
  simp [profiledLevelRSS, levelDataNormSq, levelDataShapeDot, levelShapeNormSq,
    data, shape, domestic, foreign, Fin.sum_univ_succ]
  field_simp
  ring

theorem positive_profile_formula (b : Border) :
    profiledLevelRSS positiveData positiveShape b =
      2 + 8 * (b.val - 1)^2 / (2 + b.val^2) := by
  have h : 1 + b.val ≠ 0 := ne_of_gt (by linarith [b.property])
  have hq : 2 + b.val^2 ≠ 0 := ne_of_gt (by positivity)
  simp [profiledLevelRSS, levelDataNormSq, levelDataShapeDot, levelShapeNormSq,
    positiveData, positiveShape, retained, data, shape, domestic, foreign, Fin.sum_univ_succ]
  field_simp
  ring

theorem profile_strict (b : Border) (hb : b ≠ withZero) :
    profiledLevelRSS data shape withZero < profiledLevelRSS data shape b := by
  rw [profile_formula, profile_formula]
  have hn : 2 * b.val - 1 ≠ 0 := by
    intro h; apply hb; apply Subtype.ext; dsimp [withZero]; linarith
  have hp := div_pos (mul_pos (by norm_num : (0:ℝ) < 2) (sq_pos_of_ne_zero hn))
    (show 0 < 1 + b.val^2 by positivity)
  norm_num [withZero]
  exact hp

theorem positive_profile_strict (b : Border) (hb : b ≠ withoutZero) :
    profiledLevelRSS positiveData positiveShape withoutZero <
      profiledLevelRSS positiveData positiveShape b := by
  rw [positive_profile_formula, positive_profile_formula]
  have hn : b.val - 1 ≠ 0 := by
    intro h; apply hb; apply Subtype.ext; dsimp [withoutZero]; linarith
  have hp := div_pos (mul_pos (by norm_num : (0:ℝ) < 8) (sq_pos_of_ne_zero hn))
    (show 0 < 2 + b.val^2 by positivity)
  norm_num [withoutZero]
  exact hp

/-- Named application of the generic identification theorem, with the zero retained. -/
theorem unique_with_zero : ∃! p : Border × ℝ, 0 < p.2 ∧
    ∀ q : Border × ℝ, 0 < q.2 → levelRSS data shape p ≤ levelRSS data shape q :=
  existsUnique_levelEstimator_of_strict_profile data shape withZero
    norm_pos dot_pos profile_strict

/-- The same generic theorem applies after deleting the zero. -/
theorem unique_without_zero : ∃! p : Border × ℝ, 0 < p.2 ∧
    ∀ q : Border × ℝ, 0 < q.2 →
      levelRSS positiveData positiveShape p ≤ levelRSS positiveData positiveShape q :=
  existsUnique_levelEstimator_of_strict_profile positiveData positiveShape withoutZero
    positive_norm_pos positive_dot_pos positive_profile_strict

/-- The unique minimizing pair with the observed zero is exactly `(1/2, 1)`. -/
theorem with_zero_exact (p : Border × ℝ) :
    (0 < p.2 ∧ ∀ q : Border × ℝ, 0 < q.2 →
      levelRSS data shape p ≤ levelRSS data shape q) ↔ p = (withZero, 1) := by
  have hscale : levelOptimalScale data shape withZero = 1 := by
    norm_num [levelOptimalScale, levelDataShapeDot, levelShapeNormSq,
      data, shape, domestic, foreign, withZero, Fin.sum_univ_succ]
  simpa only [hscale] using levelEstimator_eq_iff_of_strict_profile
    data shape withZero norm_pos (dot_pos withZero) profile_strict p

/-- Deleting the zero changes the unique minimizing pair to `(1, 4/3)`. -/
theorem without_zero_exact (p : Border × ℝ) :
    (0 < p.2 ∧ ∀ q : Border × ℝ, 0 < q.2 →
      levelRSS positiveData positiveShape p ≤ levelRSS positiveData positiveShape q) ↔
      p = (withoutZero, 4/3) := by
  have hscale : levelOptimalScale positiveData positiveShape withoutZero = 4 / 3 := by
    norm_num [levelOptimalScale, levelDataShapeDot, levelShapeNormSq,
      positiveData, positiveShape, retained, data, shape, domestic, foreign,
      withoutZero, Fin.sum_univ_succ]
  simpa only [hscale] using levelEstimator_eq_iff_of_strict_profile
    positiveData positiveShape withoutZero positive_norm_pos
    (positive_dot_pos withoutZero) positive_profile_strict p

/-- Exact minimizer when all four directed cells enter the objective. -/
theorem with_zero_minimizer : 0 < (1:ℝ) ∧ ∀ q : Border × ℝ, 0 < q.2 →
    levelRSS data shape (withZero, 1) ≤ levelRSS data shape q :=
  (with_zero_exact _).mpr rfl

/-- Exact minimizer on the three retained cells. -/
theorem without_zero_minimizer : 0 < (4/3:ℝ) ∧ ∀ q : Border × ℝ, 0 < q.2 →
    levelRSS positiveData positiveShape (withoutZero, 4/3) ≤
      levelRSS positiveData positiveShape q :=
  (without_zero_exact _).mpr rfl

/-- The observed zero has strictly positive fitted flow, namely one. -/
theorem zero_cell_prediction : data 1 = 0 ∧ 1 * shape withZero 1 = 1 := by
  norm_num [data, shape, withZero, foreign]

end MathEconLib.Examples.Econometrics.GravityLevelNLS
