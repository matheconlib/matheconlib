/-
Copyright (c) 2026 Feng Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Feng Lin
-/
module

import MathEconLib

/-!
# Birkhoff-Hopf contraction: API pins and rectangular applications

This client imports only the public `MathEconLib` umbrella. The pins restate the definitions and the
exact types of the nonlinear and linear estimates for integrals and matrices, so a missing export or
a changed hypothesis turns this file red.

Two matrices then exercise what the square symmetric example in
`MathEconLibExamples/PriceIndex/TwoRegionCES.lean` cannot. A matrix with two rows and three columns
detects reversed indices, and a separable matrix has zero output spread at `q = 1`.
-/

-- This module only contains `example`s and private declarations.
set_option linter.privateModule false

open MeasureTheory
open MathEconLib.BirkhoffHopf

namespace MathEconLibTest.ForMathlib.BirkhoffHopf

universe uI uJ uS

/-! ## Definitions -/

example {S : Type uS} (v : S → ℝ) : spread v = Metric.diam (Set.range v) := rfl

example {I : Type uI} {J : Type uJ} [MeasurableSpace I] (A : J → I → ℝ) :
    KernelBounds A ↔
      (∀ j, Measurable (A j)) ∧ ∃ a b : ℝ, 0 < a ∧ ∀ j i, a ≤ A j i ∧ A j i ≤ b := Iff.rfl

example {I : Type uI} {J : Type uJ} (A : J → I → ℝ) (q : ℝ) :
    CrossRatioBound A q ↔
      ∀ (j ℓ : J) (i k : I), A j i * A ℓ k ≤ q ^ 2 * (A j k * A ℓ i) := Iff.rfl

example {I : Type uI} {J : Type uJ} [MeasurableSpace I] (m : Measure I) (A : J → I → ℝ)
    (v : I → ℝ) (j : J) :
    logIntegral m A v j = Real.log (∫ i, A j i * Real.exp (v i) ∂m) := rfl

example (q s : ℝ) :
    modulus q s = 2 * Real.log ((q * Real.exp (s / 2) + 1) / (q + Real.exp (s / 2))) := rfl

/-! ## Spread and the scalar bound -/

example : ∀ {S : Type uS} (v : S → ℝ), 0 ≤ spread v := @spread_nonneg

example : ∀ {S : Type uS} {v : S → ℝ}, Bornology.IsBounded (Set.range v) →
    spread v = (⨆ s, v s) - ⨅ s, v s := @spread_eq_iSup_sub_iInf

example : ∀ {S : Type uS} {v : S → ℝ}, Bornology.IsBounded (Set.range v) → ∀ s t : S,
    |v s - v t| ≤ spread v := @abs_sub_le_spread

example : ∀ {S : Type uS} [Nonempty S] {v : S → ℝ} {c : ℝ}, (∀ s t, v s - v t ≤ c) →
    spread v ≤ c := @spread_le

example : ∀ {S : Type uS} {v : S → ℝ}, Bornology.IsBounded (Set.range v) →
    (spread v = 0 ↔ ∀ s t, v s = v t) := @spread_eq_zero_iff

example : ∀ q : ℝ, modulus q 0 = 0 := @modulus_zero

example : ∀ s : ℝ, modulus 1 s = 0 := @modulus_one

example : ∀ {q s : ℝ}, 1 < q → 0 < s → modulus q s < (q - 1) / (q + 1) * s := @modulus_lt_linear

example : ∀ {q : ℝ}, 1 < q → ∀ s : ℝ, modulus q s < 2 * Real.log q := @modulus_lt_two_mul_log

/-! ## Positive kernels -/

example : ∀ {I : Type uI} {J : Type uJ} [MeasurableSpace I] {A : J → I → ℝ}, KernelBounds A →
    ∃ q : ℝ, 1 ≤ q ∧ CrossRatioBound A q := @KernelBounds.exists_crossRatioBound

example : ∀ {I : Type uI} {J : Type uJ} [MeasurableSpace I] {m : Measure I} {A : J → I → ℝ}
    {v : I → ℝ} [IsFiniteMeasure m], m ≠ 0 → KernelBounds A → Measurable v →
    Bornology.IsBounded (Set.range v) →
    Bornology.IsBounded (Set.range (logIntegral m A v)) := @isBounded_range_logIntegral

example : ∀ {I : Type uI} {J : Type uJ} [MeasurableSpace I] [Nonempty J] {m : Measure I}
    [IsFiniteMeasure m] {A : J → I → ℝ} {q : ℝ} {v w : I → ℝ}, m ≠ 0 → KernelBounds A → 1 ≤ q →
    CrossRatioBound A q → Measurable v → Measurable w → Bornology.IsBounded (Set.range v) →
    Bornology.IsBounded (Set.range w) →
    spread (logIntegral m A v - logIntegral m A w) ≤ modulus q (spread (v - w)) :=
  @spread_logIntegral_sub_le

example : ∀ {I : Type uI} {J : Type uJ} [MeasurableSpace I] [Nonempty J] {m : Measure I}
    [IsFiniteMeasure m] {A : J → I → ℝ} {q : ℝ} {v w : I → ℝ}, m ≠ 0 → KernelBounds A → 1 ≤ q →
    CrossRatioBound A q → Measurable v → Measurable w → Bornology.IsBounded (Set.range v) →
    Bornology.IsBounded (Set.range w) →
    spread (logIntegral m A v - logIntegral m A w) ≤ (q - 1) / (q + 1) * spread (v - w) :=
  @spread_logIntegral_sub_le_linear

/-! ## Positive matrices -/

example : ∀ {I : Type uI} {J : Type uJ} [Fintype I] [Nonempty I] [Finite J] [Nonempty J]
    {A : Matrix J I ℝ} {q : ℝ}, (∀ j i, 0 < A j i) → 1 ≤ q → CrossRatioBound A q →
    ∀ v w : I → ℝ,
    spread (fun j ↦ Real.log (A.mulVec (Real.exp ∘ v) j) -
      Real.log (A.mulVec (Real.exp ∘ w) j)) ≤ modulus q (spread (v - w)) :=
  @spread_logMulVec_sub_le

example : ∀ {I : Type uI} {J : Type uJ} [Fintype I] [Nonempty I] [Finite J] [Nonempty J]
    {A : Matrix J I ℝ} {q : ℝ}, (∀ j i, 0 < A j i) → 1 ≤ q → CrossRatioBound A q →
    ∀ v w : I → ℝ,
    spread (fun j ↦ Real.log (A.mulVec (Real.exp ∘ v) j) -
      Real.log (A.mulVec (Real.exp ∘ w) j)) ≤ (q - 1) / (q + 1) * spread (v - w) :=
  @spread_logMulVec_sub_le_linear

/-! ## Two rows and three columns -/

/-- A positive matrix with two rows, three columns, and largest cross ratio four. -/
private def wide : Matrix (Fin 2) (Fin 3) ℝ := !![2, 1, 1; 1, 2, 1]

private theorem wide_pos (j : Fin 2) (i : Fin 3) : 0 < wide j i := by
  fin_cases j <;> fin_cases i <;> norm_num [wide]

private theorem crossRatioBound_wide : CrossRatioBound wide 2 := by
  intro j ℓ i k
  fin_cases j <;> fin_cases ℓ <;> fin_cases i <;> fin_cases k <;> norm_num [wide]

/-- The two log row sums of `wide`, written out. -/
private noncomputable def wideLogSum (v : Fin 3 → ℝ) : Fin 2 → ℝ :=
  ![Real.log (2 * Real.exp (v 0) + Real.exp (v 1) + Real.exp (v 2)),
    Real.log (Real.exp (v 0) + 2 * Real.exp (v 1) + Real.exp (v 2))]

private theorem log_mulVec_wide (v : Fin 3 → ℝ) (j : Fin 2) :
    Real.log (wide.mulVec (Real.exp ∘ v) j) = wideLogSum v j := by
  fin_cases j <;> simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, wide, wideLogSum]

/-- The nonlinear estimate compares two rows with a spread over three columns. -/
example (v w : Fin 3 → ℝ) :
    spread (wideLogSum v - wideLogSum w) ≤ modulus 2 (spread (v - w)) := by
  simpa only [Pi.sub_def, log_mulVec_wide] using
    spread_logMulVec_sub_le (I := Fin 3) (J := Fin 2)
      wide_pos (by norm_num) crossRatioBound_wide v w

/-- For the same matrix, the linear estimate leaves at most one third of the input spread. -/
example (v w : Fin 3 → ℝ) :
    spread (wideLogSum v - wideLogSum w) ≤ 1 / 3 * spread (v - w) := by
  have h := spread_logMulVec_sub_le_linear (I := Fin 3) (J := Fin 2)
    wide_pos (by norm_num) crossRatioBound_wide v w
  norm_num at h
  simpa only [Pi.sub_def, log_mulVec_wide] using h

/-! ## A separable matrix with `q = 1` -/

/-- A separable matrix: the second row is three times the first. -/
private def separable : Matrix (Fin 2) (Fin 3) ℝ := !![1, 2, 5; 3, 6, 15]

/-- Every cross ratio of a separable matrix is one, so changing the input shifts both log row sums
by the same amount. -/
example (v w : Fin 3 → ℝ) :
    spread (fun j ↦ Real.log (separable.mulVec (Real.exp ∘ v) j) -
      Real.log (separable.mulVec (Real.exp ∘ w) j)) = 0 := by
  have hpos (j : Fin 2) (i : Fin 3) : 0 < separable j i := by
    fin_cases j <;> fin_cases i <;> norm_num [separable]
  have hcross : CrossRatioBound separable 1 := by
    intro j ℓ i k
    fin_cases j <;> fin_cases ℓ <;> fin_cases i <;> fin_cases k <;> norm_num [separable]
  refine le_antisymm ?_ (spread_nonneg _)
  simpa only [modulus_one] using spread_logMulVec_sub_le hpos le_rfl hcross v w

end MathEconLibTest.ForMathlib.BirkhoffHopf
