/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

import MathEconLib.Spatial.EllisonGlaeser
import Mathlib.Tactic.NormNum

/-! # Observed concentration without a location model -/

open MathEconLib.Probability MathEconLib.Spatial.EllisonGlaeser

variable {R P : Type*} [Fintype R] [Fintype P]

example [DecidableEq R] (x : FinDist R) (z : FinDist P) (v : P → R) :
    ofLocations x z v = index x (z.map v) z.herfindahl := rfl

example {x y : FinDist R} {h g : ℝ} (hx : x.herfindahl < 1) (hh : h < 1) :
    index x y h = g ↔ raw x y = (1 - x.herfindahl) * (g + (1 - g) * h) :=
  index_eq_iff hx hh

/-- With equal regional employment and two equal plants, splitting them across
regions gives less concentration than under independent location choices. -/
example : ofLocations FinDist.uniform FinDist.uniform (fun i : Bool ↦ i) = -1 := by
  have hid : (FinDist.uniform (α := Bool)).map (fun i ↦ i) = FinDist.uniform :=
    FinDist.finMixture_pure_right _
  rw [ofLocations, hid]
  norm_num [index, raw, FinDist.herfindahl, Fintype.sum_bool]

/-- Putting both plants in the same region attains one. -/
example : ofLocations FinDist.uniform FinDist.uniform (fun _ : Bool ↦ true) = 1 := by
  norm_num [ofLocations, index, raw, FinDist.herfindahl, FinDist.map_apply,
    Finset.sum_filter, Fintype.sum_bool]

example [DecidableEq P] (x : FinDist R) (i : P) :
    ¬0 < (1 - x.herfindahl) * (1 - (FinDist.pure i).herfindahl) := by
  rw [(FinDist.pure i).herfindahl_eq_one_iff.mpr ⟨i, rfl⟩]
  simp
