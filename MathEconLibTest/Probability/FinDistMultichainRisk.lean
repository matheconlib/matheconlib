/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.Probability.FinDist.MultichainRisk
import Mathlib.Tactic.NormNum

/-!
# Permanent wage differences and fresh pay shocks

The first bit fixes the wage regime (±2). The second bit is redrawn every
period and adds a shock (±1). The persistent coefficient is four and the
within-regime coefficient is one. A training state illustrates the role of
stationary initialization.
-/

open MathEconLib.Probability FinDist Filter Topology

-- Regression tests only.
set_option linter.privateModule false

namespace MultichainRiskTest

private noncomputable def jobs (i : Bool × Bool) : FinDist (Bool × Bool) :=
  mixture ⟨1 / 2, by constructor <;> norm_num⟩
    (FinDist.pure (i.1, false)) (FinDist.pure (i.1, true))

private noncomputable def gain (i : Bool × Bool) : ℝ := if i.1 then 2 else -2
private noncomputable def shock (i : Bool × Bool) : ℝ := if i.2 then 1 else -1

private theorem stationary : finMixture FinDist.uniform jobs = FinDist.uniform := by
  apply FinDist.ext
  rintro ⟨a,b⟩
  rw [finMixture_pmf]
  simp only [jobs, mixture_pmf, pure_pmf]
  cases a <;> cases b <;>
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, uniform_pmf]

private theorem harmonic (i : Bool × Bool) : (jobs i).expect gain = gain i := by
  rcases i with ⟨a,b⟩
  cases a <;> norm_num [jobs, gain, expect_mixture, expect_pure]

private theorem equation (i : Bool × Bool) :
    (gain + shock) i + ((jobs i).expect shock - shock i) = gain i := by
  have h : (jobs i).expect shock = 0 := by
    norm_num [jobs, shock, expect_mixture, expect_pure]
  rw [Pi.add_apply, h]
  abel

example :
    let X := cumulativeRisk FinDist.uniform jobs (gain + shock)
    (∀ N : ℕ, X N = N ^ 2 * 4 + cumulativeRisk FinDist.uniform jobs shock N) ∧
    Tendsto (fun n : ℕ ↦ X n / (n : ℝ) ^ 2) atTop (𝓝 4) ∧
    Tendsto (fun n : ℕ ↦ (X n - n ^ 2 * 4) / n) atTop (𝓝 1) := by
  have eg : FinDist.uniform.expect gain = 0 := by
    norm_num [gain, expect_eq_sum, Fintype.sum_prod_type, Fintype.sum_bool, uniform_pmf]
  have er := (mean_eq_regime_gain stationary equation).trans eg
  have q : FinDist.uniform.expect (fun i ↦ gain i ^ 2) = 4 := by
    norm_num [gain, expect_eq_sum, Fintype.sum_prod_type, Fintype.sum_bool, uniform_pmf]
  have w (i : Bool × Bool) :
      (jobs i).expect (fun j ↦ (shock j - (jobs i).expect shock) ^ 2) = 1 := by
    norm_num [jobs, shock, expect_mixture, expect_pure]
  refine ⟨fun N ↦ ?_, ?_, ?_⟩
  · simpa only [er, eg, sub_zero, q, add_sub_cancel_left] using
      multichain_variance stationary harmonic equation N
  · simpa only [er, eg, sub_zero, q] using
      multichain_average_variance stationary harmonic equation
  · simpa only [er, eg, sub_zero, q, w, expect_const] using
      multichain_within_rate stationary harmonic equation

private noncomputable def train : Option Bool → FinDist (Option Bool)
  | none => mixture ⟨1 / 2, by constructor <;> norm_num⟩
      (FinDist.pure (some false)) (FinDist.pure (some true))
  | some i => FinDist.pure (some i)

private noncomputable def pay : Option Bool → ℝ
  | none => 0
  | some false => -2
  | some true => 2

-- Starting in training, the initial gain is known and the residual is
-- identically zero, yet two-period earnings have second moment four.
example : (∀ i, (train i).expect pay = pay i) ∧
    (FinDist.pure none).expect (fun i ↦ pay i ^ 2) = 0 ∧
    cumulativeRisk (FinDist.pure none) train pay 2 = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    cases i <;> norm_num [pay, train, expect_pure, expect_mixture]
  · norm_num [pay, expect_pure]
  · norm_num [cumulativeRisk, cumulativeSquare, pay, train, expect_pure, expect_mixture]

end MultichainRiskTest
