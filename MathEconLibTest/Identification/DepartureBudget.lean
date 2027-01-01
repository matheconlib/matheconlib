/-
Copyright (c) 2027 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLib.Identification.DepartureBudget

/-! # Interface checks for signed sensitivity bounds without application imports -/

-- This module contains only signature tests.
set_option linter.privateModule false

open MathEconLib.Identification.DepartureBudget

variable {I : Type*} [Fintype I] (w : I → ℝ) {r : I → ℝ}

example {z : I → ℝ} (hz : z ∈ departures r) : |bias w z| ≤ total w r :=
  abs_bias_le w hz

example (hr : ∀ i, 0 ≤ r i) :
    bias w '' departures r = Set.Icc (-(total w r)) (total w r) :=
  image_eq_Icc w hr

example (hr : ∀ i, 0 ≤ r i) (D : ℝ) :
    (∀ z ∈ departures r, 0 < D - bias w z) ↔ total w r < D :=
  positive_iff w hr D

example (hr : ∀ i, 0 ≤ r i) (j : I) (D : ℝ) :
    ((∀ z ∈ departures (exactAt r j), 0 < D - bias w z) ∧
      (∃ z ∈ departures r, D - bias w z ≤ 0)) ↔
      total w r - |w j| * r j < D ∧ D ≤ total w r :=
  pivotal_iff w hr j D
