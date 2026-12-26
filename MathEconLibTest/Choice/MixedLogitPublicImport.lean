/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLib.Choice.Stochastic.MixedLogit

/-!
# Public mixed-logit utility recovery API

Import only the public mixed-logit module. The signatures retain arbitrary finite menus and
measurable taste spaces, with no moment assumptions on the taste shifts.
-/

open MeasureTheory MathEconLib.Probability
open MathEconLib.Choice.Stochastic.MixedLogit
open scoped BigOperators

example {J T : Type*} [Fintype J] (v : T → J → ℝ) (u : J → ℝ) (t : T) (j : J) :
    conditionalShare v u t j =
      Real.exp (u j + v t j) / ∑ k, Real.exp (u k + v t k) := rfl

example {J T : Type*} [Fintype J] [MeasurableSpace T]
    (μ : Measure T) (v : T → J → ℝ) (u : J → ℝ) (j : J) :
    share μ v u j = ∫ t, conditionalShare v u t j ∂μ := rfl

example {J T : Type*} [Fintype J] [MeasurableSpace T]
    (μ : Measure T) (v : T → J → ℝ) (u : J → ℝ) (c : ℝ) :
    share μ v (fun k ↦ u k + c) = share μ v u :=
  share_add_const μ v u c

example {J T : Type*} [Fintype J] [MeasurableSpace T]
    (μ : Measure T) [IsProbabilityMeasure μ] (v : T → J → ℝ)
    (hv : ∀ j, AEMeasurable (fun t ↦ v t j) μ)
    (o : J) (s : FinDist J) (hs : ∀ j, 0 < s.pmf j) :
    ∃! u, u o = 0 ∧ share μ v u = s.pmf :=
  existsUnique_utility μ v hv o s hs
