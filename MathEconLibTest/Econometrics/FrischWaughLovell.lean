/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples

/-!
# Frisch–Waugh–Lovell API

Compatibility examples pinning the public statements of the Frisch–Waugh–Lovell example
through the public examples umbrella.
-/

set_option linter.privateModule false

open scoped InnerProductSpace
open MathEconLib.Examples.Econometrics

namespace EconometricsCompatibility

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section

variable {ι : Type*} [Finite ι]

example (x : ι → E) : (Submodule.span ℝ (Set.range x)).HasOrthogonalProjection :=
  hasOrthogonalProjection_span_range x

example (x : ι → E) (v : E) :
    v ∈ (Submodule.span ℝ (Set.range x))ᗮ ↔ ∀ i, ⟪v, x i⟫_ℝ = 0 :=
  mem_orthogonal_span_range_iff x v

end

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

example (x : ι → E) (y : E) (c : ι → ℝ) :
    IsLeastSquaresCoeff x y c ↔ ∀ c' : ι → ℝ, ‖y - ∑ j, c j • x j‖ ≤ ‖y - ∑ j, c' j • x j‖ :=
  isLeastSquaresCoeff_iff_norm_le x y c

example (x₁ : ι → E) (x₂ : κ → E) (y : E) (c₂ : κ → ℝ) :
    (∃ c₁, IsLeastSquaresCoeff (Sum.elim x₁ x₂) y (Sum.elim c₁ c₂)) ↔
      IsLeastSquaresCoeff (fun k ↦ residualMaker x₁ (x₂ k)) (residualMaker x₁ y) c₂ :=
  frisch_waugh_lovell x₂ y c₂

example (x₁ : ι → E) (x₂ : κ → E) {y : E} {c₁ : ι → ℝ} {c₂ : κ → ℝ}
    (h : IsLeastSquaresCoeff (Sum.elim x₁ x₂) y (Sum.elim c₁ c₂)) :
    y - (∑ i, c₁ i • x₁ i + ∑ k, c₂ k • x₂ k) =
      residualMaker x₁ y - ∑ k, c₂ k • residualMaker x₁ (x₂ k) :=
  residual_eq_of_isLeastSquaresCoeff x₂ h

example (x₁ : ι → E) (x₂ : κ → E) (y : E) (c₂ : κ → ℝ) :
    IsLeastSquaresCoeff (fun k ↦ residualMaker x₁ (x₂ k)) y c₂ ↔
      IsLeastSquaresCoeff (fun k ↦ residualMaker x₁ (x₂ k)) (residualMaker x₁ y) c₂ :=
  isLeastSquaresCoeff_residualized_iff x₂ y c₂

example (x₁ : ι → E) (u v : E) :
    ⟪residualMaker x₁ u, v⟫_ℝ = ⟪u, residualMaker x₁ v⟫_ℝ :=
  inner_residualMaker_left u v

example (o v : E) : residualMaker (fun _ : Unit ↦ o) v = v - (⟪o, v⟫_ℝ / ‖o‖ ^ 2) • o :=
  residualMaker_const o v

example (o x y : E) (b : ℝ) :
    (∃ a : Unit → ℝ, IsLeastSquaresCoeff (Sum.elim (fun _ : Unit ↦ o) fun _ : Unit ↦ x) y
        (Sum.elim a fun _ ↦ b)) ↔
      b * ‖x - (⟪o, x⟫_ℝ / ‖o‖ ^ 2) • o‖ ^ 2 =
        ⟪y - (⟪o, y⟫_ℝ / ‖o‖ ^ 2) • o, x - (⟪o, x⟫_ℝ / ‖o‖ ^ 2) • o⟫_ℝ :=
  exists_isLeastSquaresCoeff_intercept_iff o x y b

example (b : ℝ) :
    (∃ a : Unit → ℝ, IsLeastSquaresCoeff
        (Sum.elim (fun _ : Unit ↦ FWLExamples.one) fun _ : Unit ↦ FWLExamples.regressor)
        FWLExamples.outcome (Sum.elim a fun _ ↦ b)) ↔ b = 7 / 2 :=
  FWLExamples.sample_slope_iff b

/-! ### Rank-deficient application -/

example (b : ℝ) :
    ∃ a : Unit → ℝ, IsLeastSquaresCoeff
      (Sum.elim (fun _ : Unit ↦ FWLExamples.one) (fun _ : Unit ↦ FWLExamples.one))
      FWLExamples.outcome (Sum.elim a (fun _ ↦ b)) :=
  FWLExamples.redundant_intercept_every_slope b

example (a b : ℝ) :
    IsLeastSquaresCoeff
      (Sum.elim (fun _ : Unit ↦ FWLExamples.one) (fun _ : Unit ↦ FWLExamples.one))
      FWLExamples.outcome (Sum.elim (fun _ ↦ a) (fun _ ↦ b)) ↔ a + b = 4 :=
  FWLExamples.redundant_intercept_coeff_iff a b

example (a b : ℝ)
    (h : IsLeastSquaresCoeff
      (Sum.elim (fun _ : Unit ↦ FWLExamples.one) (fun _ : Unit ↦ FWLExamples.one))
      FWLExamples.outcome (Sum.elim (fun _ ↦ a) (fun _ ↦ b))) :
    a • FWLExamples.one + b • FWLExamples.one = (4 : ℝ) • FWLExamples.one :=
  FWLExamples.redundant_intercept_fittedValue a b h

end EconometricsCompatibility
