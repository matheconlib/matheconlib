/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two interacting coefficient cuts in a Leontief system

For X = 1 - A, decreasing two input coefficients adds two matrix singletons to X.
The two-cut value can be computed through a 2 × 2 feedback matrix formed from X⁻¹.
The matrix step is an application of Mathlib's existing Woodbury identity
`Matrix.add_mul_mul_inv_eq_sub`, not a new inverse identity. The scalar
cross-interaction accounts for lost downstream exposure when the cuts overlap.

This companion to MEL #1569 and #1450 is conditional on an invertible initial X
and the stated feedback conditions. Positivity of the two-cut denominator alone
is not a productivity certificate. Feasibility and nonnegative inverse for cuts
of a productive nonnegative technology are the separate #1410/#1418 results.
-/

@[expose] public section

noncomputable section

namespace MathEconLibExamples.Leontief.TwoCuts

open Matrix

/-- Two scalar feedback factors and the two cross-feedback entries. -/
def denominator (a b m n h g : ℝ) : ℝ := a * b - h * g * m * n

/-- Simultaneous savings, for two initial priced input exposures u,w and demands x,y. -/
def jointGain (a b m n h g u w x y : ℝ) : ℝ :=
  (h * b * u * x + g * a * w * y - h * g * (m * u * y + n * w * x)) /
    denominator a b m n h g

/-- The new second feedback denominator after first applying the first cut. -/
theorem sequential_denominator (a b m n h g : ℝ) (ha : a ≠ 0) :
    b - h * g * m * n / a = denominator a b m n h g / a := by
  unfold denominator
  field_simp [ha]

/-- Sequential valuation requires only the original scalar exposures and feedback. -/
theorem sequential_gain (a b m n h g u w x y : ℝ) (ha : a ≠ 0)
    (hd : denominator a b m n h g ≠ 0) :
    h * u * x / a +
      g * (w - h * m * u / a) * (y - h * n * x / a) /
        (b - h * g * m * n / a) =
      jointGain a b m n h g u w x y := by
  rw [sequential_denominator a b m n h g ha]
  unfold jointGain
  field_simp [ha, hd]; unfold denominator; ring

/-- Relabeling the two cuts preserves their common denominator. -/
theorem denominator_swap (a b m n h g : ℝ) :
    denominator a b m n h g = denominator b a n m g h := by
  unfold denominator
  ring

/-- Relabeling the two cuts preserves simultaneous value. -/
theorem jointGain_swap (a b m n h g u w x y : ℝ) :
    jointGain a b m n h g u w x y = jointGain b a n m g h w u y x := by
  unfold jointGain
  rw [← denominator_swap a b m n h g]
  congr 1
  ring

/-- Exact excess of standalone gains over joint gain, retaining the two residual
downstream quantities after the other cut. -/
theorem cross_premium (a b m n h g u w x y : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : denominator a b m n h g ≠ 0) :
    h * u * x / a + g * w * y / b - jointGain a b m n h g u w x y =
      h * g * (m * u * (y - h * n * x / a) +
        n * w * (x - g * m * y / b)) / denominator a b m n h g := by
  unfold jointGain
  field_simp [ha, hb, hd]; unfold denominator; ring

/-- Under nonnegative feedback, exposures, residual demand and intensities, standalone
pricing does not underestimate the joint savings. -/
theorem cross_premium_nonneg (a b m n h g u w x y : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : 0 < denominator a b m n h g)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hh : 0 ≤ h) (hg : 0 ≤ g)
    (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hy : 0 ≤ y - h * n * x / a) (hx : 0 ≤ x - g * m * y / b) :
    jointGain a b m n h g u w x y ≤ h * u * x / a + g * w * y / b := by
  apply sub_nonneg.mp
  rw [cross_premium _ _ _ _ _ _ _ _ _ _ ha hb hd.ne']
  exact div_nonneg (mul_nonneg (mul_nonneg hh hg)
    (add_nonneg (mul_nonneg (mul_nonneg hm hu) hy)
      (mul_nonneg (mul_nonneg hn hw) hx))) hd.le

/-- Nonnegative second feedback after a first cut certifies the joint denominator. -/
theorem denominator_pos_of_updated_feedback (a f m n h g : ℝ)
    (ha : 0 < a) (hg : 0 ≤ g) (hf : 0 ≤ f - h * m * n / a) :
    0 < denominator a (1 + g * f) m n h g := by
  have he : 0 < 1 + g * (f - h * m * n / a) :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hg hf)
  have heq : denominator a (1 + g * f) m n h g =
      a * (1 + g * (f - h * m * n / a)) := by
    unfold denominator
    field_simp [ha.ne']
    ring
  rw [heq]
  exact mul_pos ha he

section MatrixCuts

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Two columns carrying the cut intensities. -/
def cutColumns (i k : I) (h g : ℝ) : Matrix I (Fin 2) ℝ :=
  Matrix.single i 0 h + Matrix.single k 1 g

/-- Two rows identifying the directly exposed users. -/
def cutRows (j l : I) : Matrix (Fin 2) I ℝ :=
  Matrix.single 0 j 1 + Matrix.single 1 l 1

omit [Fintype I] in
/-- Factoring two entry cuts works even when some of the indices agree. -/
theorem cutFactors (i j k l : I) (h g : ℝ) :
    cutColumns i k h g * cutRows j l = Matrix.single i j h + Matrix.single k l g := by
  norm_num [cutColumns, cutRows, Matrix.add_mul, Matrix.mul_add,
    Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne]

/-- Feedback matrix expressed entirely through the original Leontief inverse. -/
def feedback (L : Matrix I I ℝ) (i j k l : I) (h g : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  1 + cutRows j l * L * cutColumns i k h g

/-- Exact 2 × 2 feedback entries; opposite indices matter. -/
theorem feedback_eq (L : Matrix I I ℝ) (i j k l : I) (h g : ℝ) :
    feedback L i j k l h g =
      !![1 + h * L j i, g * L j k; h * L l i, 1 + g * L l k] := by
  unfold feedback cutRows cutColumns
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.single_mul_mul_single]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [Matrix.add_apply, Matrix.single_apply, Matrix.one_apply, mul_comm]

/-- Determinant of the feedback matrix controls the two-cut Woodbury correction. -/
theorem feedback_det (L : Matrix I I ℝ) (i j k l : I) (h g : ℝ) :
    (feedback L i j k l h g).det =
      denominator (1 + h * L j i) (1 + g * L l k) (L j k) (L l i) h g := by
  rw [feedback_eq, Matrix.det_fin_two_of]
  unfold denominator
  ring

/-- The exact inverse from the original matrix and the small feedback inverse. -/
def inverseFromFeedback (X : Matrix I I ℝ) (i j k l : I) (h g : ℝ) : Matrix I I ℝ :=
  X⁻¹ - X⁻¹ * cutColumns i k h g * (feedback X⁻¹ i j k l h g)⁻¹ *
    cutRows j l * X⁻¹

/-- Native Mathlib Woodbury client: two entry reductions need only the original
inverse and a 2 × 2 inverse. This is valid without any productivity assumption. -/
theorem inverse_two_cuts (X : Matrix I I ℝ) (i j k l : I) (h g : ℝ)
    (hX : IsUnit X)
    (hD : denominator (1 + h * X⁻¹ j i) (1 + g * X⁻¹ l k)
      (X⁻¹ j k) (X⁻¹ l i) h g ≠ 0) :
    (X + Matrix.single i j h + Matrix.single k l g)⁻¹ =
      inverseFromFeedback X i j k l h g := by
  have hF : IsUnit (feedback X⁻¹ i j k l h g) :=
    (feedback X⁻¹ i j k l h g).isUnit_iff_isUnit_det.mpr
      (isUnit_iff_ne_zero.mpr (by rwa [feedback_det]))
  have hF' : IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ +
      cutRows j l * X⁻¹ * cutColumns i k h g) := by
    simpa only [inv_one, feedback] using hF
  have he := Matrix.add_mul_mul_inv_eq_sub X (cutColumns i k h g)
    (1 : Matrix (Fin 2) (Fin 2) ℝ) (cutRows j l) hX isUnit_one hF'
  simpa only [Matrix.mul_one, inv_one, cutFactors, inverseFromFeedback, feedback,
    ← add_assoc] using he

/-- The simultaneous matrix inverse computed from the original technology is order independent. -/
theorem inverseFromFeedback_swap (X : Matrix I I ℝ) (i j k l : I) (h g : ℝ)
    (hX : IsUnit X)
    (hD : denominator (1 + h * X⁻¹ j i) (1 + g * X⁻¹ l k)
      (X⁻¹ j k) (X⁻¹ l i) h g ≠ 0) :
    inverseFromFeedback X i j k l h g = inverseFromFeedback X k l i j g h := by
  have hD' : denominator (1 + g * X⁻¹ l k) (1 + h * X⁻¹ j i)
      (X⁻¹ l i) (X⁻¹ j k) g h ≠ 0 := by
    rwa [← denominator_swap]
  rw [← inverse_two_cuts X i j k l h g hX hD,
    ← inverse_two_cuts X k l i j g h hX hD']
  congr 1
  ac_rfl

/-- An explicit inverse for the 2 × 2 feedback matrix. -/
theorem feedback_inv (L : Matrix I I ℝ) (i j k l : I) (h g : ℝ)
    (hd : denominator (1 + h * L j i) (1 + g * L l k) (L j k) (L l i) h g ≠ 0) :
    (feedback L i j k l h g)⁻¹ =
      let d := denominator (1 + h * L j i) (1 + g * L l k) (L j k) (L l i) h g
      !![(1 + g * L l k) / d, -(g * L j k) / d;
        -(h * L l i) / d, (1 + h * L j i) / d] := by
  apply Matrix.inv_eq_right_inv
  rw [feedback_eq]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
    field_simp [hd] <;> unfold denominator <;> ring

private theorem column_zero (L : Matrix I I ℝ) (i k : I) (h g : ℝ) (a : I) :
    (L * cutColumns i k h g) a 0 = L a i * h := by
  norm_num [cutColumns, Matrix.mul_add, Matrix.add_apply, Matrix.mul_single_apply_of_ne]

private theorem column_one (L : Matrix I I ℝ) (i k : I) (h g : ℝ) (a : I) :
    (L * cutColumns i k h g) a 1 = L a k * g := by
  norm_num [cutColumns, Matrix.mul_add, Matrix.add_apply, Matrix.mul_single_apply_of_ne]

private theorem row_zero (L : Matrix I I ℝ) (j l b : I) :
    (cutRows j l * L) 0 b = L j b := by
  norm_num [cutRows, Matrix.add_mul, Matrix.add_apply, Matrix.single_mul_apply_of_ne]

private theorem row_one (L : Matrix I I ℝ) (j l b : I) :
    (cutRows j l * L) 1 b = L l b := by
  norm_num [cutRows, Matrix.add_mul, Matrix.add_apply, Matrix.single_mul_apply_of_ne]

/-- Entrywise saving computed entirely by original inverse entries. -/
theorem inverse_entry_saving (X : Matrix I I ℝ) (i j k l : I) (h g : ℝ)
    (hX : IsUnit X)
    (hd : denominator (1 + h * X⁻¹ j i) (1 + g * X⁻¹ l k)
      (X⁻¹ j k) (X⁻¹ l i) h g ≠ 0) (a b : I) :
    X⁻¹ a b - (X + Matrix.single i j h + Matrix.single k l g)⁻¹ a b =
      jointGain (1 + h * X⁻¹ j i) (1 + g * X⁻¹ l k) (X⁻¹ j k) (X⁻¹ l i)
        h g (X⁻¹ a i) (X⁻¹ a k) (X⁻¹ j b) (X⁻¹ l b) := by
  rw [inverse_two_cuts X i j k l h g hX hd]
  unfold inverseFromFeedback
  rw [Matrix.sub_apply, sub_sub_cancel]
  rw [show X⁻¹ * cutColumns i k h g * (feedback X⁻¹ i j k l h g)⁻¹ *
      cutRows j l * X⁻¹ =
      (X⁻¹ * cutColumns i k h g * (feedback X⁻¹ i j k l h g)⁻¹) *
        (cutRows j l * X⁻¹) by rw [Matrix.mul_assoc]]
  have hmul (t : Fin 2) :
      (X⁻¹ * cutColumns i k h g * (feedback X⁻¹ i j k l h g)⁻¹) a t =
        (X⁻¹ * cutColumns i k h g) a 0 * (feedback X⁻¹ i j k l h g)⁻¹ 0 t +
          (X⁻¹ * cutColumns i k h g) a 1 * (feedback X⁻¹ i j k l h g)⁻¹ 1 t := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  rw [Matrix.mul_apply, Fin.sum_univ_two, hmul 0, hmul 1,
    feedback_inv X⁻¹ i j k l h g hd]
  simp only [column_zero, column_one, row_zero, row_one]
  norm_num [jointGain]; field_simp [hd]; ring

/-- Scalar Sherman–Morrison update in entry notation, without a new matrix carrier. -/
def entryCut (L : Matrix I I ℝ) (i j : I) (h : ℝ) : Matrix I I ℝ :=
  Matrix.of fun a b => L a b - h * L a i * L j b / (1 + h * L j i)

/-- Two sequential scalar entry updates equal the exact simultaneous inverse. -/
theorem inverse_two_sequential (X : Matrix I I ℝ) (i j k l : I) (h g : ℝ)
    (hX : IsUnit X) (ha : 1 + h * X⁻¹ j i ≠ 0)
    (hd : denominator (1 + h * X⁻¹ j i) (1 + g * X⁻¹ l k)
      (X⁻¹ j k) (X⁻¹ l i) h g ≠ 0) :
    (X + Matrix.single i j h + Matrix.single k l g)⁻¹ =
      entryCut (entryCut X⁻¹ i j h) k l g := by
  ext a b
  have he := inverse_entry_saving X i j k l h g hX hd a b
  have hs := sequential_gain (1 + h * X⁻¹ j i) (1 + g * X⁻¹ l k)
    (X⁻¹ j k) (X⁻¹ l i) h g (X⁻¹ a i) (X⁻¹ a k) (X⁻¹ j b) (X⁻¹ l b) ha hd
  have hden : 1 + g * (X⁻¹ l k - h * X⁻¹ l i * X⁻¹ j k / (1 + h * X⁻¹ j i)) =
      (1 + g * X⁻¹ l k) - h * g * X⁻¹ j k * X⁻¹ l i / (1 + h * X⁻¹ j i) := by
    ring
  simp only [entryCut, Matrix.of_apply]
  rw [hden]
  rw [show h * X⁻¹ a i * X⁻¹ j k = h * X⁻¹ j k * X⁻¹ a i by ring]
  linarith only [he, hs]

end MatrixCuts

end MathEconLibExamples.Leontief.TwoCuts
