/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

import MathEconLib

/-!
# Least stationary law of a finite transition

State zero stays put with probability one half and otherwise moves to state one. States one
and two are absorbing. The least stationary law is the point mass at one.
-/

open Filter MathEconLib MathEconLib.Probability MeasureTheory
open scoped Topology

set_option linter.privateModule false

namespace MathEconLibTest.FinDistLeastStationary

open FinDist

private noncomputable def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

private noncomputable def rows (i : Fin 3) : FinDist (Fin 3) :=
  if i = 0 then mixture half (pure 0) (pure 1) else pure i

private theorem rows_increasing (i j : Fin 3) (hij : i ≤ j) :
    StochasticLE (rows i).toMeasure (rows j).toMeasure := by
  rw [stochasticLE_toMeasure_iff_expect_le]
  intro u hu
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · simp [rows, hi, hj]
    · have h0 := hu (show (0 : Fin 3) ≤ j by omega)
      have h1 := hu (show (1 : Fin 3) ≤ j by omega)
      simp [rows, hi, hj, expect_mixture, expect_pure, smul_eq_mul, half]
      linarith
  · have hj : j ≠ 0 := by omega
    simpa [rows, hi, hj, expect_pure] using hu hij

private theorem pure_one_fixed : finMixture (pure 1) rows = pure 1 := by
  simp [finMixture_pure_left, rows]

private theorem stationary_zero_mass (ν : FinDist (Fin 3)) (hν : finMixture ν rows = ν) :
    ν.pmf 0 = 0 := by
  have h := congrArg (fun d : FinDist (Fin 3) ↦ d.pmf 0) hν
  change (finMixture ν rows).pmf 0 = ν.pmf 0 at h
  rw [finMixture_pmf, Fin.sum_univ_three] at h
  norm_num [rows, mixture_pmf, pure_pmf, half, ← pmf_eq_coe] at h
  linarith

private theorem least_stationary_is_pure_one (μ : FinDist (Fin 3))
    (hμ : finMixture μ rows = μ)
    (hleast : ∀ ν : FinDist (Fin 3), finMixture ν rows = ν →
      StochasticLE μ.toMeasure ν.toMeasure) :
    μ = FinDist.pure (1 : Fin 3) := by
  have h0 := stationary_zero_mass μ hμ
  have h1 := stochasticLE_toMeasure_iff_probEvent_Iic_le.1
    (hleast _ pure_one_fixed) (1 : Fin 3)
  have hsum := μ.sum_one
  norm_num [probEvent_eq_sum_ite, Fin.sum_univ_three, Set.mem_Iic, ← pmf_eq_coe,
    pure_pmf, h0] at h1
  simp only [Fin.sum_univ_three, h0, zero_add] at hsum
  have hmass1 : μ.pmf 1 = 1 := by linarith [μ.nonneg 2]
  have hmass2 : μ.pmf 2 = 0 := by linarith
  apply FinDist.ext
  intro a
  fin_cases a <;> norm_num [pure_pmf, h0, hmass1, hmass2, ← pmf_eq_coe]

example : Tendsto (fun n ↦ ((fun d : FinDist (Fin 3) ↦ finMixture d rows)^[n]) (pure 0))
    atTop (𝓝 (pure 1)) := by
  obtain ⟨μ, hlim, hfix, hleast⟩ :=
    exists_least_stationary_finMixture 0 (fun a ↦ by omega) rows rows_increasing
  rw [← least_stationary_is_pure_one μ hfix hleast]
  exact hlim

example : finMixture (pure 2) rows = pure 2 := by
  simp [finMixture_pure_left, rows]

end MathEconLibTest.FinDistLeastStationary
