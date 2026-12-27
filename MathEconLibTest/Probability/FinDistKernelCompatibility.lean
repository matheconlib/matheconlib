/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import Mathlib.Probability.Kernel.Invariance
import Mathlib.Tactic.NormNum

/-!
# Public finite transition/kernel compatibility

Pin the heterogeneous source and target signatures and the composition law.
The destination measurable space is arbitrary in the measure-application theorem.
-/

-- This regression-only module intentionally exports no declarations.
set_option linter.privateModule false

open MeasureTheory ProbabilityTheory MathEconLib.Probability
open scoped ProbabilityTheory

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B]

example (P : A → FinDist B) (a : A) : FinDist.toKernel P a = (P a).toMeasure :=
  FinDist.toKernel_apply P a

example (P : A → FinDist B) : IsMarkovKernel (FinDist.toKernel P) :=
  inferInstance

example (μ : FinDist A) (P : A → FinDist B) :
    (FinDist.finMixture μ P).toMeasure = FinDist.toKernel P ∘ₘ μ.toMeasure :=
  FinDist.toMeasure_finMixture μ P

example [MeasurableSingletonClass B] [MeasurableSpace C]
    (P : A → FinDist B) (Q : B → FinDist C) :
    FinDist.toKernel (fun a ↦ FinDist.finMixture (P a) Q) =
      FinDist.toKernel Q ∘ₖ FinDist.toKernel P :=
  FinDist.toKernel_finMixture P Q

/-- Finite two-step propagation agrees with applying the composed kernel to the initial law. -/
example [MeasurableSingletonClass B] [MeasurableSpace C]
    (μ : FinDist A) (P : A → FinDist B) (Q : B → FinDist C) :
    (FinDist.finMixture (FinDist.finMixture μ P) Q).toMeasure =
      (FinDist.toKernel Q ∘ₖ FinDist.toKernel P) ∘ₘ μ.toMeasure := by
  rw [FinDist.toMeasure_finMixture, FinDist.toMeasure_finMixture, Measure.comp_assoc]

/-- Finite stationarity is exactly Mathlib kernel invariance on a finite discrete space.
This is a test-local client, not a second public stationarity predicate. -/
private theorem stationary_iff_invariant (μ : FinDist A) (P : A → FinDist A) :
    FinDist.finMixture μ P = μ ↔ (FinDist.toKernel P).Invariant μ.toMeasure := by
  change FinDist.finMixture μ P = μ ↔ FinDist.toKernel P ∘ₘ μ.toMeasure = μ.toMeasure
  rw [← FinDist.toMeasure_finMixture]
  constructor
  · exact congrArg FinDist.toMeasure
  · intro h
    apply FinDist.toPMF_injective
    exact PMF.toMeasure_injective h

/-- A point mass is invariant precisely when its own transition row leaves it unchanged.
No condition on any other row is necessary. -/
private theorem pure_invariant_iff [DecidableEq A] (P : A → FinDist A) (a : A) :
    (FinDist.toKernel P).Invariant (FinDist.pure a).toMeasure ↔ P a = FinDist.pure a := by
  rw [← stationary_iff_invariant]
  have hstep : FinDist.finMixture (FinDist.pure a) P = P a := by
    apply FinDist.toPMF_injective
    rw [FinDist.toPMF_finMixture, FinDist.toPMF_pure, PMF.pure_bind]
  rw [hstep]

/-- Absorption is a positive witness; the other point mass is not invariant. -/
example [DecidableEq A] (a b : A) (hab : a ≠ b) :
    (FinDist.toKernel (fun _ : A ↦ FinDist.pure b)).Invariant (FinDist.pure b).toMeasure ∧
      ¬ (FinDist.toKernel (fun _ : A ↦ FinDist.pure b)).Invariant (FinDist.pure a).toMeasure := by
  constructor
  · exact (pure_invariant_iff _ b).2 rfl
  · intro h
    have heq := (pure_invariant_iff _ a).1 h
    have hm := congrArg (fun d : FinDist A ↦ d.pmf b) heq
    rw [FinDist.pure_pmf_self, FinDist.pure_pmf_of_ne hab] at hm
    exact one_ne_zero hm

/-! ## Employment transition regression (#464)

State 0 is employed and state 1 unemployed. Employment persists with
probability 9/10; unemployed workers find employment with probability 2/5.
The explicit stationary law assigns 4/5 mass to employment. This tests the
kernel bridge before the separate general existence theorem is integrated.
-/

private noncomputable def employmentLaw : FinDist (Fin 2) :=
  FinDist.mixture ⟨(4 : ℝ) / 5, by constructor <;> norm_num⟩
    (FinDist.pure 0) (FinDist.pure 1)

private noncomputable def employmentRow (i : Fin 2) : FinDist (Fin 2) :=
  if i = 0 then
    FinDist.mixture ⟨(9 : ℝ) / 10, by constructor <;> norm_num⟩
      (FinDist.pure 0) (FinDist.pure 1)
  else
    FinDist.mixture ⟨(2 : ℝ) / 5, by constructor <;> norm_num⟩
      (FinDist.pure 0) (FinDist.pure 1)

private theorem binary_mixture_mass_zero (t : unitInterval) :
    (FinDist.mixture t (FinDist.pure (0 : Fin 2)) (FinDist.pure 1)).pmf 0 = (t : ℝ) := by
  rw [FinDist.mixture_pmf, FinDist.pure_pmf_self,
    FinDist.pure_pmf_of_ne (show (1 : Fin 2) ≠ 0 by decide), mul_one, mul_zero, add_zero]

private theorem binary_mixture_mass_one (t : unitInterval) :
    (FinDist.mixture t (FinDist.pure (0 : Fin 2)) (FinDist.pure 1)).pmf 1 =
      1 - (t : ℝ) := by
  rw [FinDist.mixture_pmf, FinDist.pure_pmf_of_ne (show (0 : Fin 2) ≠ 1 by decide),
    FinDist.pure_pmf_self, mul_zero, mul_one, zero_add]

private theorem employment_mass_zero : employmentLaw.pmf 0 = (4 : ℝ) / 5 := by
  unfold employmentLaw
  rw [binary_mixture_mass_zero]

private theorem employment_mass_one : employmentLaw.pmf 1 = (1 : ℝ) / 5 := by
  unfold employmentLaw
  rw [binary_mixture_mass_one]
  norm_num

private theorem employment_stationary :
    FinDist.finMixture employmentLaw employmentRow = employmentLaw := by
  have h00 : (employmentRow 0).pmf 0 = (9 : ℝ) / 10 := by
    rw [employmentRow, ite_eq_left rfl, binary_mixture_mass_zero]
  have h01 : (employmentRow 0).pmf 1 = (1 : ℝ) / 10 := by
    rw [employmentRow, ite_eq_left rfl, binary_mixture_mass_one]
    norm_num
  have h10 : (employmentRow 1).pmf 0 = (2 : ℝ) / 5 := by
    rw [employmentRow, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), binary_mixture_mass_zero]
  have h11 : (employmentRow 1).pmf 1 = (3 : ℝ) / 5 := by
    rw [employmentRow, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), binary_mixture_mass_one]
    norm_num
  apply FinDist.ext
  intro i
  rw [FinDist.finMixture_pmf, Fin.sum_univ_two, employment_mass_zero, employment_mass_one]
  by_cases hi : i = 0
  · subst i
    rw [h00, h10, employment_mass_zero]
    norm_num
  · have hi' : i = 1 := by omega
    subst i
    rw [h01, h11, employment_mass_one]
    norm_num

/-- The explicit employment law is invariant as a measure as well as a finite
distribution. The measurable structure need only have measurable singletons. -/
example [MeasurableSpace (Fin 2)] [MeasurableSingletonClass (Fin 2)] :
    (FinDist.toKernel employmentRow).Invariant employmentLaw.toMeasure :=
  (stationary_iff_invariant employmentLaw employmentRow).mp employment_stationary

/-- The invariant law has the intended economic interpretation:
four fifths employed and one fifth unemployed. -/
example : employmentLaw.pmf 0 = (4 : ℝ) / 5 ∧
    employmentLaw.pmf 1 = (1 : ℝ) / 5 :=
  ⟨employment_mass_zero, employment_mass_one⟩
