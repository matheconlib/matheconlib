/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# The Frisch–Waugh–Lovell theorem

Regress an outcome `y` on two groups of regressors, `x₁` and `x₂`. The Frisch–Waugh–Lovell theorem
states that the coefficients on `x₂` are the coefficients from regressing the residuals of `y`
on the residuals of `x₂`, where both are residualized against `x₁`, and that the two regressions
have the same residuals. With `x₁` the constant regressor, residualizing is demeaning, so the
slopes of a regression with an intercept are the slopes of the demeaned regression.

The development is coordinate free. Observations live in a real inner product space `E`; for
data with `n` observations, `E` is `EuclideanSpace ℝ (Fin n)` and each regressor is a column of
the design matrix. A least-squares coefficient vector is defined by the normal equations, which
`isLeastSquaresCoeff_iff_norm_le` identifies with minimization of the residual norm. Residualizing
against `x₁` is the orthogonal projection onto the orthogonal complement of the span of `x₁`.

This formulation extends the classical coefficient identity to sets of least-squares solutions.
No rank condition is assumed. The theorem identifies the sets of least-squares coefficients, so it
holds whether or not the coefficients are unique. The examples below include a redundant constant
regressor: every second-block coefficient extends to a long-regression solution.

## Main definitions

* `IsLeastSquaresCoeff`: The residual from coefficients `c` is orthogonal to every regressor.
* `residualMaker`: Orthogonal projection onto the orthogonal complement of the span of `x₁`.

## Main statements

* `isLeastSquaresCoeff_iff_norm_le`: The normal equations characterize least squares.
* `frisch_waugh_lovell`: `c₂` is the `x₂`-block of a least-squares coefficient vector for the
  long regression iff it is a least-squares coefficient vector for the residualized regression.
* `residual_eq_of_isLeastSquaresCoeff`: The two regressions have the same residual.
* `isLeastSquaresCoeff_residualized_iff`: Residualizing the outcome is unnecessary; regressing
  `y` itself on the residualized `x₂` gives the same coefficients (Lovell 1963).

## References

Ragnar Frisch and Frederick V. Waugh (1933), *Partial Time Regressions as Compared with
Individual Trends*, *Econometrica* **1**(4), 387–401.
[DOI: 10.2307/1907330](https://doi.org/10.2307/1907330).

Michael C. Lovell (1963), *Seasonal Adjustment of Economic Time Series and Multiple Regression
Analysis*, *Journal of the American Statistical Association* **58**(304), 993–1010.
[DOI: 10.1080/01621459.1963.10480682](https://doi.org/10.1080/01621459.1963.10480682).
Section 4, the general theorem with residualized outcome and regressors.
-/

@[expose] public section

open Submodule
open scoped InnerProductSpace

namespace MathEconLib.Examples.Econometrics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The coefficients `c` solve the least-squares normal equations for regressing `y` on the
regressors `x`: the residual `y - ∑ j, c j • x j` is orthogonal to every regressor. -/
def IsLeastSquaresCoeff (x : ι → E) (y : E) (c : ι → ℝ) : Prop :=
  ∀ i, ⟪y - ∑ j, c j • x j, x i⟫_ℝ = 0

omit [Fintype ι] in
/-- A vector is orthogonal to the span of the regressors iff it is orthogonal to each of them. -/
theorem mem_orthogonal_span_range_iff [Finite ι] (x : ι → E) (v : E) :
    v ∈ (span ℝ (Set.range x))ᗮ ↔ ∀ i, ⟪v, x i⟫_ℝ = 0 := by
  have := Fintype.ofFinite ι
  rw [mem_orthogonal']
  constructor
  · exact fun h i ↦ h _ (subset_span ⟨i, rfl⟩)
  · intro h u hu
    obtain ⟨a, rfl⟩ := (mem_span_range_iff_exists_fun ℝ).mp hu
    simp [inner_sum, inner_smul_right, h]

/-- The normal equations say that the residual lies in the orthogonal complement of the span of
the regressors. -/
theorem isLeastSquaresCoeff_iff_mem_orthogonal (x : ι → E) (y : E) (c : ι → ℝ) :
    IsLeastSquaresCoeff x y c ↔ y - ∑ j, c j • x j ∈ (span ℝ (Set.range x))ᗮ :=
  (mem_orthogonal_span_range_iff x _).symm

/-- **Least squares.** The coefficients `c` solve the normal equations iff their residual has the
smallest norm among all coefficient vectors. -/
theorem isLeastSquaresCoeff_iff_norm_le (x : ι → E) (y : E) (c : ι → ℝ) :
    IsLeastSquaresCoeff x y c ↔ ∀ c' : ι → ℝ, ‖y - ∑ j, c j • x j‖ ≤ ‖y - ∑ j, c' j • x j‖ := by
  set K := span ℝ (Set.range x)
  have hmem : ∀ c' : ι → ℝ, ∑ j, c' j • x j ∈ K := fun c' ↦
    (mem_span_range_iff_exists_fun ℝ).mpr ⟨c', rfl⟩
  rw [isLeastSquaresCoeff_iff_mem_orthogonal, mem_orthogonal',
    ← norm_eq_iInf_iff_real_inner_eq_zero K (hmem c)]
  constructor
  · intro h c'
    rw [h]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
      (⟨_, hmem c'⟩ : K)
  · intro h
    refine le_antisymm (le_ciInf fun w ↦ ?_) (ciInf_le ⟨0, Set.forall_mem_range.mpr
      fun _ ↦ norm_nonneg _⟩ (⟨_, hmem c⟩ : K))
    obtain ⟨w, hw⟩ := w
    obtain ⟨c', rfl⟩ := (mem_span_range_iff_exists_fun ℝ).mp hw
    exact h c'

section FrischWaughLovell

variable (x₁ : ι → E) (x₂ : κ → E)

omit [Fintype ι] in
/-- The span of finitely many regressors admits an orthogonal projection. -/
instance hasOrthogonalProjection_span_range [Finite ι] :
    (span ℝ (Set.range x₁)).HasOrthogonalProjection := by
  have := FiniteDimensional.span_of_finite ℝ (Set.finite_range x₁)
  infer_instance

/-- The residual maker for `x₁`: orthogonal projection onto the orthogonal complement of the span
of `x₁`, sending a vector to its least-squares residual after regression on `x₁`. -/
noncomputable def residualMaker : E →L[ℝ] E :=
  (span ℝ (Set.range x₁))ᗮ.starProjection

variable {x₁}

/-- The residual maker fixes vectors orthogonal to `x₁`. -/
theorem residualMaker_eq_self {v : E} (hv : v ∈ (span ℝ (Set.range x₁))ᗮ) :
    residualMaker x₁ v = v :=
  starProjection_eq_self_iff.mpr hv

/-- The residual maker sends the span of `x₁` to zero. -/
theorem residualMaker_eq_zero {v : E} (hv : v ∈ span ℝ (Set.range x₁)) :
    residualMaker x₁ v = 0 := by
  rw [residualMaker, starProjection_orthogonal_val, starProjection_eq_self_iff.mpr hv, sub_self]

/-- The residual maker is self-adjoint. -/
theorem inner_residualMaker_left (u v : E) :
    ⟪residualMaker x₁ u, v⟫_ℝ = ⟪u, residualMaker x₁ v⟫_ℝ :=
  inner_starProjection_left_eq_right _ u v

/-- Residuals after regression on `x₁` lie in the orthogonal complement of its span. -/
theorem residualMaker_mem_orthogonal (v : E) :
    residualMaker x₁ v ∈ (span ℝ (Set.range x₁))ᗮ := by
  rw [residualMaker, starProjection_orthogonal_val]
  exact sub_starProjection_mem_orthogonal v

/-- The part of a vector removed by the residual maker is its fitted value, which lies in the
span of `x₁`. -/
theorem sub_residualMaker_mem (v : E) : v - residualMaker x₁ v ∈ span ℝ (Set.range x₁) := by
  rw [residualMaker, starProjection_orthogonal_val, sub_sub_cancel]
  exact starProjection_apply_mem _ _

/-- The residual maker is linear in a regression combination. -/
theorem residualMaker_sub_sum (y : E) (c₂ : κ → ℝ) :
    residualMaker x₁ (y - ∑ k, c₂ k • x₂ k) =
      residualMaker x₁ y - ∑ k, c₂ k • residualMaker x₁ (x₂ k) := by
  simp [map_sub, map_sum, map_smul]

/-- The long regression combination over `ι ⊕ κ` splits into its two blocks. -/
theorem sum_elim_smul (c₁ : ι → ℝ) (c₂ : κ → ℝ) :
    ∑ s, Sum.elim c₁ c₂ s • Sum.elim x₁ x₂ s = ∑ i, c₁ i • x₁ i + ∑ k, c₂ k • x₂ k := by
  simp [Fintype.sum_sum_type]

/-- **Same residuals.** If `(c₁, c₂)` solves the long regression, its residual is the residual of
regressing the residualized outcome on the residualized `x₂` with coefficients `c₂`. -/
theorem residual_eq_of_isLeastSquaresCoeff {y : E} {c₁ : ι → ℝ} {c₂ : κ → ℝ}
    (h : IsLeastSquaresCoeff (Sum.elim x₁ x₂) y (Sum.elim c₁ c₂)) :
    y - (∑ i, c₁ i • x₁ i + ∑ k, c₂ k • x₂ k) =
      residualMaker x₁ y - ∑ k, c₂ k • residualMaker x₁ (x₂ k) := by
  set r := y - (∑ i, c₁ i • x₁ i + ∑ k, c₂ k • x₂ k)
  have hr : r ∈ (span ℝ (Set.range x₁))ᗮ :=
    (mem_orthogonal_span_range_iff x₁ r).mpr fun i ↦ by
      simpa [r, sum_elim_smul] using h (Sum.inl i)
  have hfit : ∑ i, c₁ i • x₁ i ∈ span ℝ (Set.range x₁) :=
    (mem_span_range_iff_exists_fun ℝ).mpr ⟨c₁, rfl⟩
  have hsplit : y - ∑ k, c₂ k • x₂ k = r + ∑ i, c₁ i • x₁ i := by
    simp only [r]
    abel
  rw [← residualMaker_sub_sum, hsplit, map_add, residualMaker_eq_self hr,
    residualMaker_eq_zero hfit, add_zero]

/-- **Frisch–Waugh–Lovell.** The coefficients `c₂` are the `x₂`-block of some least-squares
coefficient vector for regressing `y` on `x₁` and `x₂` together iff they are least-squares
coefficients for regressing the residualized outcome on the residualized `x₂`. -/
theorem frisch_waugh_lovell (y : E) (c₂ : κ → ℝ) :
    (∃ c₁, IsLeastSquaresCoeff (Sum.elim x₁ x₂) y (Sum.elim c₁ c₂)) ↔
      IsLeastSquaresCoeff (fun k ↦ residualMaker x₁ (x₂ k)) (residualMaker x₁ y) c₂ := by
  constructor
  · rintro ⟨c₁, h⟩ k
    rw [← residual_eq_of_isLeastSquaresCoeff x₂ h]
    set r := y - (∑ i, c₁ i • x₁ i + ∑ k, c₂ k • x₂ k)
    have hr : r ∈ (span ℝ (Set.range x₁))ᗮ :=
      (mem_orthogonal_span_range_iff x₁ r).mpr fun i ↦ by
        simpa [r, sum_elim_smul] using h (Sum.inl i)
    rw [← inner_residualMaker_left, residualMaker_eq_self hr]
    simpa [r, sum_elim_smul] using h (Sum.inr k)
  · intro h
    have hr : residualMaker x₁ y - ∑ k, c₂ k • residualMaker x₁ (x₂ k) ∈
        (span ℝ (Set.range x₁))ᗮ := by
      rw [← residualMaker_sub_sum x₂ y c₂]
      exact residualMaker_mem_orthogonal _
    have hfit : y - ∑ k, c₂ k • x₂ k -
        (residualMaker x₁ y - ∑ k, c₂ k • residualMaker x₁ (x₂ k)) ∈ span ℝ (Set.range x₁) := by
      rw [← residualMaker_sub_sum x₂ y c₂]
      exact sub_residualMaker_mem _
    set r := residualMaker x₁ y - ∑ k, c₂ k • residualMaker x₁ (x₂ k)
    obtain ⟨c₁, hc₁⟩ := (mem_span_range_iff_exists_fun ℝ).mp hfit
    have hres : y - (∑ i, c₁ i • x₁ i + ∑ k, c₂ k • x₂ k) = r := by
      rw [hc₁]
      abel
    refine ⟨c₁, fun s ↦ ?_⟩
    rw [sum_elim_smul, hres]
    cases s with
    | inl i => exact (mem_orthogonal_span_range_iff x₁ r).mp hr i
    | inr k =>
      rw [Sum.elim_inr, ← residualMaker_eq_self hr, inner_residualMaker_left]
      exact h k

/-- **Lovell (1963).** Residualizing the outcome is unnecessary: regressing `y` on the residualized
`x₂` gives the same least-squares coefficients as regressing the residualized outcome. -/
theorem isLeastSquaresCoeff_residualized_iff (y : E) (c₂ : κ → ℝ) :
    IsLeastSquaresCoeff (fun k ↦ residualMaker x₁ (x₂ k)) y c₂ ↔
      IsLeastSquaresCoeff (fun k ↦ residualMaker x₁ (x₂ k)) (residualMaker x₁ y) c₂ := by
  have key : ∀ k, ⟪y - ∑ j, c₂ j • residualMaker x₁ (x₂ j), residualMaker x₁ (x₂ k)⟫_ℝ =
      ⟪residualMaker x₁ y - ∑ j, c₂ j • residualMaker x₁ (x₂ j), residualMaker x₁ (x₂ k)⟫_ℝ := by
    intro k
    rw [show y - ∑ j, c₂ j • residualMaker x₁ (x₂ j) = (y - residualMaker x₁ y) +
        (residualMaker x₁ y - ∑ j, c₂ j • residualMaker x₁ (x₂ j)) by abel, inner_add_left,
      inner_right_of_mem_orthogonal (sub_residualMaker_mem y) (residualMaker_mem_orthogonal _),
      zero_add]
  exact forall_congr' fun k ↦ by rw [key]

end FrischWaughLovell

section Intercept

/-- Residualizing against a single regressor `o` subtracts the projection onto its span. For the
all-ones observation vector this is demeaning. If `o = 0`, the projection is zero; the formula
uses Lean's total division and makes no claim about a uniquely determined coefficient. -/
theorem residualMaker_const (o v : E) :
    residualMaker (fun _ : Unit ↦ o) v = v - (⟪o, v⟫_ℝ / ‖o‖ ^ 2) • o := by
  simp only [residualMaker, starProjection_orthogonal_val, Set.range_const]
  rw [starProjection_singleton]
  rfl

/-- With a single regressor `u`, the normal equation reads `c ‖u‖² = ⟪y, u⟫`. -/
theorem isLeastSquaresCoeff_const_iff (u y : E) (c : Unit → ℝ) :
    IsLeastSquaresCoeff (fun _ ↦ u) y c ↔ c () * ‖u‖ ^ 2 = ⟪y, u⟫_ℝ := by
  simp only [IsLeastSquaresCoeff, Fintype.univ_unit, Finset.sum_singleton, inner_sub_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, forall_const, sub_eq_zero]
  exact eq_comm

/-- **Partial regression with a single control.** In the regression of `y` on `o` and `x`, a slope
`b` belongs to a least-squares solution iff it solves the normal equation after projecting `y`
and `x` off the span of `o`. For an all-ones observation vector `o`, this is the usual intercept
and demeaning result. -/
theorem exists_isLeastSquaresCoeff_intercept_iff (o x y : E) (b : ℝ) :
    (∃ a : Unit → ℝ, IsLeastSquaresCoeff (Sum.elim (fun _ : Unit ↦ o) fun _ : Unit ↦ x) y
        (Sum.elim a fun _ ↦ b)) ↔
      b * ‖x - (⟪o, x⟫_ℝ / ‖o‖ ^ 2) • o‖ ^ 2 =
        ⟪y - (⟪o, y⟫_ℝ / ‖o‖ ^ 2) • o, x - (⟪o, x⟫_ℝ / ‖o‖ ^ 2) • o⟫_ℝ := by
  rw [frisch_waugh_lovell, isLeastSquaresCoeff_const_iff, residualMaker_const, residualMaker_const]

end Intercept

/-! ### A three-observation sample -/

namespace FWLExamples

/-- The constant regressor for three observations. -/
noncomputable abbrev one : EuclideanSpace ℝ (Fin 3) := !₂[1, 1, 1]

/-- The regressor in the sample. -/
noncomputable abbrev regressor : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 2]

/-- The outcome in the sample. -/
noncomputable abbrev outcome : EuclideanSpace ℝ (Fin 3) := !₂[1, 3, 8]

/-- The intercept `1 / 2` and slope `7 / 2` solve the normal equations of the sample. -/
theorem isLeastSquaresCoeff_sample :
    IsLeastSquaresCoeff (Sum.elim (fun _ : Unit ↦ one) fun _ : Unit ↦ regressor) outcome
      (Sum.elim (fun _ ↦ 1 / 2) fun _ ↦ 7 / 2) := by
  rintro (_ | _) <;>
    norm_num [PiLp.inner_apply, Fin.sum_univ_three, Fintype.sum_sum_type]

/-- By Frisch–Waugh–Lovell, `7 / 2` is the only least-squares slope in the sample: it is the slope
of the demeaned outcome `(-3, -1, 4)` on the demeaned regressor `(-1, 0, 1)`. -/
theorem sample_slope_iff (b : ℝ) :
    (∃ a : Unit → ℝ, IsLeastSquaresCoeff (Sum.elim (fun _ : Unit ↦ one) fun _ : Unit ↦ regressor)
        outcome (Sum.elim a fun _ ↦ b)) ↔ b = 7 / 2 := by
  rw [exists_isLeastSquaresCoeff_intercept_iff]
  norm_num [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_three]
  constructor <;> intro h <;> linarith

/-! ### A rank-deficient regression

Both regressor blocks contain the same constant vector. Residualizing the second block against
the first therefore gives zero. Every second-block coefficient is admissible, although the
least-squares fitted value is fixed.
-/

/-- FWL applies to redundant controls: every slope extends to a long-regression solution when
the two regressors are identical. -/
theorem redundant_intercept_every_slope (b : ℝ) :
    ∃ a : Unit → ℝ, IsLeastSquaresCoeff
      (Sum.elim (fun _ : Unit ↦ one) (fun _ : Unit ↦ one)) outcome
      (Sum.elim a (fun _ ↦ b)) := by
  rw [frisch_waugh_lovell]
  have hz : residualMaker (fun _ : Unit ↦ one) one = 0 :=
    residualMaker_eq_zero (subset_span ⟨(), rfl⟩)
  intro k
  simp [hz]

/-- The two coefficients are nonunique: precisely the pairs summing to four solve the
normal equations of the redundant-intercept sample. -/
theorem redundant_intercept_coeff_iff (a b : ℝ) :
    IsLeastSquaresCoeff (Sum.elim (fun _ : Unit ↦ one) (fun _ : Unit ↦ one)) outcome
      (Sum.elim (fun _ ↦ a) (fun _ ↦ b)) ↔ a + b = 4 := by
  constructor
  · intro h
    have h0 := h (Sum.inl ())
    norm_num [PiLp.inner_apply, Fin.sum_univ_three, Fintype.sum_sum_type] at h0
    linarith
  · intro h
    rintro (_ | _) <;>
      norm_num [PiLp.inner_apply, Fin.sum_univ_three, Fintype.sum_sum_type] <;> linarith

/-- Every least-squares coefficient pair for the redundant-intercept sample gives the same
fitted vector, namely four times the constant regressor. -/
theorem redundant_intercept_fittedValue (a b : ℝ)
    (h : IsLeastSquaresCoeff (Sum.elim (fun _ : Unit ↦ one) (fun _ : Unit ↦ one)) outcome
      (Sum.elim (fun _ ↦ a) (fun _ ↦ b))) :
    a • one + b • one = (4 : ℝ) • one := by
  rw [← add_smul, (redundant_intercept_coeff_iff a b).mp h]

end FWLExamples

end MathEconLib.Examples.Econometrics
