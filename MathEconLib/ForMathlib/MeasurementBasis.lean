/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Stable selection of a finite spanning measurement family

The determinant-exchange mechanism is credited to the Apache-2.0 anonymous
development at constantterm/gln, revision 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474,
ForMathlib/LinearAlgebra/Determinant/MaximalDeterminantBasis.lean
(`Module.exists_basis_subfamily_weighted_repr_le` and
`Matrix.exists_abs_inv_mul_le_one`). This is a direct native matrix proof and
does not import any GLn source or depend on its analytic results. The source
uses the classical maximal-volume basis argument. See Awerbuch and Kleinberg,
*Online Linear Optimization and Adaptive Routing*, §2.2, Proposition 2.2
(https://www.cs.cornell.edu/courses/cs683/2007sp/papers/OLSP.pdf), for the
unweighted barycentric spanner argument; no priority claim.

Applications: finite linear measurements, calibration, bounded-error forecasts.
A rank-size set of actual normalized measurements suffices; the exact noise
amplification is the weighted l1 norm of each reconstruction row.
-/

@[expose] public section

open scoped BigOperators
namespace MathEconLib.MeasurementBasis

variable {K I : Type*} [Fintype K] [DecidableEq K] [Finite I]

/-- Matrix with selected measurement vectors as columns. -/
def columns (a : I → K → ℝ) (p : K → I) : Matrix K K ℝ :=
  fun k j ↦ a (p j) k

omit [Finite I] in
/-- A nonzero determinant certifies that no measurement was selected twice. -/
theorem selected_injective (a : I → K → ℝ) (p : K → I)
    (h : (columns a p).det ≠ 0) : Function.Injective p := by
  intro i j hij
  by_contra hne
  exact h ((columns a p).det_zero_of_column_eq hne (fun k ↦ by simp [columns, hij]))

/-- If an invertible selected family exists, a maximal absolute determinant family
has all interpolation coefficients bounded by one. -/
theorem exists_maxdet_basis (a : I → K → ℝ)
    (h : ∃ p : K → I, (columns a p).det ≠ 0) :
    ∃ (p : K → I) (c : I → K → ℝ), (columns a p).det ≠ 0 ∧
      (∀ i j, |c i j| ≤ 1) ∧
      ∀ i k, a i k = ∑ j, c i j * a (p j) k := by
  classical
  obtain ⟨p₀, hp₀⟩ := h
  let _ : Nonempty (K → I) := ⟨p₀⟩
  obtain ⟨p, hp⟩ := Finite.exists_max (fun p : K → I ↦ |(columns a p).det|)
  let B := columns a p
  have hB : B.det ≠ 0 := abs_pos.mp ((abs_pos.mpr hp₀).trans_le (hp p₀))
  let c : I → K → ℝ := fun i j ↦ B.cramer (a i) j / B.det
  refine ⟨p, c, hB, ?_, ?_⟩
  · intro i j
    have he : columns a (Function.update p j i) = B.updateCol j (a i) := by
      ext k l
      rw [Matrix.updateCol_apply]
      by_cases hl : l = j
      · subst l
        simp [columns]
      · simp [columns, B, hl, Function.update_of_ne]
    have hb := hp (Function.update p j i)
    rw [he, ← Matrix.cramer_apply] at hb
    change |B.cramer (a i) j / B.det| ≤ 1
    rw [abs_div, div_le_one (abs_pos.mpr hB)]
    exact hb
  · intro i k
    have hv := congrFun (B.mulVec_cramer (a i)) k
    change ∑ j, B k j * B.cramer (a i) j = B.det * a i k at hv
    symm
    calc
      ∑ j, c i j * a (p j) k =
          (∑ j, B k j * B.cramer (a i) j) / B.det := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        change (B.cramer (a i) j / B.det) * B k j = _
        ring
      _ = a i k := by rw [hv, mul_comm]; exact mul_div_cancel_right₀ _ hB

/-- Normalize each candidate measurement by its error allowance before taking
the determinant. The existence hypothesis only asks for one invertible
normalized family; it does not ask for the whole matrix to be square. -/
theorem exists_weighted_basis (a : I → K → ℝ) (ε : I → ℝ) (hε : ∀ i, 0 < ε i)
    (h : ∃ p : K → I, (columns (fun i k ↦ a i k / ε i) p).det ≠ 0) :
    ∃ (p : K → I) (c : I → K → ℝ),
      (columns (fun i k ↦ a i k / ε i) p).det ≠ 0 ∧
      (∀ i j, |c i j| * ε (p j) ≤ ε i) ∧
      ∀ i k, a i k = ∑ j, c i j * a (p j) k := by
  classical
  obtain ⟨p, d, hp, hd, hr⟩ := exists_maxdet_basis (fun i k ↦ a i k / ε i) h
  let c : I → K → ℝ := fun i j ↦ d i j * ε i / ε (p j)
  refine ⟨p, c, hp, ?_, ?_⟩
  · intro i j
    change |d i j * ε i / ε (p j)| * ε (p j) ≤ ε i
    rw [abs_div, abs_mul, abs_of_pos (hε i), abs_of_pos (hε (p j)),
      div_mul_cancel₀ _ (hε (p j)).ne']
    exact mul_le_of_le_one_left (hε i).le (hd i j)
  · intro i k
    have ht := congrArg (fun z : ℝ ↦ ε i * z) (hr i k)
    change ε i * (a i k / ε i) =
      ε i * ∑ j, d i j * (a (p j) k / ε (p j)) at ht
    rw [mul_comm (ε i), div_mul_cancel₀ _ (hε i).ne', Finset.mul_sum] at ht
    rw [ht]
    apply Finset.sum_congr rfl
    intro j _
    change ε i * (d i j * (a (p j) k / ε (p j))) = _
    dsimp [c]
    ring

omit [DecidableEq K] in
/-- Exact weighted noise amplification of a single linear reconstruction row. -/
theorem noise_bound (c e ε : K → ℝ) (he : ∀ j, |e j| ≤ ε j) :
    |∑ j, c j * e j| ≤ ∑ j, |c j| * ε j := by
  calc
    |∑ j, c j * e j| ≤ ∑ j, |c j * e j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (he j) (abs_nonneg _)

omit [DecidableEq K] in
/-- Independent bounded errors can attain the weighted row norm. -/
theorem noise_attains (c ε : K → ℝ) (hε : ∀ j, 0 ≤ ε j) :
    ∃ e : K → ℝ, (∀ j, |e j| ≤ ε j) ∧
      |∑ j, c j * e j| = ∑ j, |c j| * ε j := by
  let e : K → ℝ := fun j ↦ if 0 ≤ c j then ε j else -ε j
  have he (j : K) : |e j| = ε j := by
    by_cases hj : 0 ≤ c j <;> simp [e, hj, abs_of_nonneg (hε j)]
  have hs (j : K) : c j * e j = |c j| * ε j := by
    by_cases hj : 0 ≤ c j
    · simp [e, hj, abs_of_nonneg hj]
    · simp only [e, ite_eq_right hj, abs_of_neg (lt_of_not_ge hj)]
      ring
  refine ⟨e, fun j ↦ (he j).le, ?_⟩
  simp_rw [hs]
  exact abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (hε j))

/-- A selected rank-size family reconstructs every linear measurement within
rank times its own normalization tolerance, uniformly over bounded perturbations. -/
theorem weighted_prediction_bound (a : I → K → ℝ) (ε : I → ℝ)
    (hε : ∀ i, 0 < ε i)
    (h : ∃ p : K → I, (columns (fun i k ↦ a i k / ε i) p).det ≠ 0) :
    ∃ (p : K → I) (c : I → K → ℝ),
      (∀ i k, a i k = ∑ j, c i j * a (p j) k) ∧
      ∀ i (e : K → ℝ), (∀ j, |e j| ≤ ε (p j)) →
        |∑ j, c i j * e j| ≤ (Fintype.card K : ℝ) * ε i := by
  obtain ⟨p, c, _, hc, hr⟩ := exists_weighted_basis a ε hε h
  refine ⟨p, c, hr, fun i e he ↦ (noise_bound (c i) e (ε ∘ p) he).trans ?_⟩
  calc
    ∑ j, |c i j| * ε (p j) ≤ ∑ _ : K, ε i :=
      Finset.sum_le_sum fun j _ ↦ hc i j
    _ = _ := by simp

omit [DecidableEq K] [Finite I] in
/-- The linear reconstruction uses the selected observations themselves.
Its prediction error is exactly the weighted sum of observation errors. -/
theorem prediction_error (a : I → K → ℝ) (p : K → I) (c : I → K → ℝ)
    (hr : ∀ i k, a i k = ∑ j, c i j * a (p j) k)
    (x e : K → ℝ) (i : I) :
    (∑ j, c i j * ((∑ k, a (p j) k * x k) + e j)) -
      (∑ k, a i k * x k) = ∑ j, c i j * e j := by
  have h : (∑ j, c i j * (∑ k, a (p j) k * x k)) = ∑ k, a i k * x k := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← hr]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, h]
  ring

end MathEconLib.MeasurementBasis
