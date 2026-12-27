/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.Stochastic.MixedLogit.Logit
public import MathEconLib.Choice.Stochastic.MixedLogit.Normalization
public import MathEconLib.Choice.Stochastic.MixedLogit.Mixture
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Mixed-logit shares

Measurable real-valued type utilities give positive individual taste factors. Their probability
mixture is a continuous, face-preserving share system with strict group substitution on the
closed attraction simplex. At exponentially normalized utilities, these shares equal the usual
mixed-logit integral. No boundedness or moment assumption on type utilities is required.
-/

@[expose] public section

namespace MathEconLib.Choice.Stochastic.MixedLogit

open MeasureTheory
open scoped BigOperators

variable {J : Type*} [Fintype J]
variable {T : Type*} [MeasurableSpace T]

/-- Population shares with type utilities `v` and common relative attractions `x`. -/
noncomputable def mixedShare (μ : Measure T) (v : T → J → ℝ) (x : J → ℝ) : J → ℝ :=
  mixture μ (fun t ↦ logit (fun j ↦ Real.exp (v t j))) x

/-- Almost-everywhere measurable type utilities make each individual share measurable. -/
theorem logit_aestronglyMeasurable (μ : Measure T) (v : T → J → ℝ)
    (hv : ∀ j, AEMeasurable (fun t ↦ v t j) μ) (x : J → ℝ) (j : J) :
    AEStronglyMeasurable (fun t ↦ logit (fun k ↦ Real.exp (v t k)) x j) μ := by
  have hweight (k : J) : AEMeasurable (fun t ↦ Real.exp (v t k) * x k) μ :=
    (hv k).exp.mul_const (x k)
  exact ((hweight j).div (Finset.aemeasurable_fun_sum _ fun k _ ↦ hweight k)).aestronglyMeasurable

/-- Probability mixtures of logit shares are continuous and preserve all simplex faces. -/
theorem mixedShare_shareSystem (μ : Measure T) [IsProbabilityMeasure μ]
    (v : T → J → ℝ) (hv : ∀ j, AEMeasurable (fun t ↦ v t j) μ) :
    ShareSystem (mixedShare μ v) := by
  apply mixture_shareSystem
  · exact Filter.Eventually.of_forall fun t ↦ logit_shareSystem (fun j ↦ Real.exp_pos (v t j))
  · exact fun x _ j ↦ logit_aestronglyMeasurable μ v hv x j

/-- Probability mixtures of logit shares retain strict group substitution. -/
theorem mixedShare_gains (μ : Measure T) [IsProbabilityMeasure μ]
    (v : T → J → ℝ) (hv : ∀ j, AEMeasurable (fun t ↦ v t j) μ) :
    Gains (mixedShare μ v) := by
  apply mixture_gains
  · exact Filter.Eventually.of_forall fun t ↦ logit_shareSystem (fun j ↦ Real.exp_pos (v t j))
  · exact fun x _ j ↦ logit_aestronglyMeasurable μ v hv x j
  · exact Filter.Eventually.of_forall fun t ↦ logit_gains (fun j ↦ Real.exp_pos (v t j))

/-- At normalized exponential attractions, population shares have the usual mixed-logit form.
This algebraic identity holds for every measure; probability and measurability assumptions are
needed only for the share-system and substitution results above. -/
theorem mixedShare_attraction (μ : Measure T) (v : T → J → ℝ)
    (u : J → ℝ) (j : J) :
    mixedShare μ v (attraction u) j =
      ∫ t, Real.exp (u j + v t j) / (∑ k, Real.exp (u k + v t k)) ∂μ := by
  let : Nonempty J := ⟨j⟩
  unfold mixedShare mixture
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  calc
    logit (fun k ↦ Real.exp (v t k)) (attraction u) j =
        logit (fun k ↦ Real.exp (v t k)) (fun k ↦ Real.exp (u k)) j := by
      change logit _ (fun k ↦ Real.exp (u k) / ∑ l, Real.exp (u l)) j = _
      simpa only [div_eq_mul_inv, mul_comm] using
        congrFun (logit_scale (fun k ↦ Real.exp (v t k)) (fun k ↦ Real.exp (u k))
          (inv_pos.mpr (exp_sum_pos u))) j
    _ = _ := by simp only [logit, Real.exp_add, mul_comm]

end MathEconLib.Choice.Stochastic.MixedLogit
