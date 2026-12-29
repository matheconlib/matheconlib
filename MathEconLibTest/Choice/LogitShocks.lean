/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

import MathEconLib.Choice

/-! # Random utility through the choice API -/

open MathEconLib.Choice MathEconLib.Choice.Stochastic.LogitShocks
open MathEconLib.Preferences Real

variable {J : Type*} [Fintype J]

example (a e : J → ℝ) (i : J) (he : ∀ j, 0 < e j) :
    e ∈ wins a i ↔
      maximizers (Preference.ofUtility (fun j ↦ log (a j) - log (e j))) Set.univ = {i} :=
  wins_iff_maximizers a e i he

example (u : J → ℝ) (i : J) :
    (shocks J).real (wins (fun j ↦ exp (u j)) i) = exp (u i) / ∑ j, exp (u j) :=
  win_probability_exp u i

/-- Positive taste factors a and attractions x enter multiplicatively. -/
example (a x : J → ℝ) (ha : ∀ j, 0 < a j) (hx : ∀ j, 0 < x j) (i : J) :
    (shocks J).real (wins (fun j ↦ a j * x j) i) = a i * x i / ∑ j, a j * x j :=
  win_probability (fun j ↦ mul_pos (ha j) (hx j)) i
