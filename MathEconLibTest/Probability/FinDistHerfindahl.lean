/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

import MathEconLib

/-!
# Herfindahl index through the public import

Check the collision interpretation, the exact dispersion criterion and the boundary
where dividing by one minus concentration would lose identification.
-/

open MathEconLib.Probability

variable {ι : Type*} [Fintype ι] (d : FinDist ι)

example : d.herfindahl = ∑ i, d i ^ 2 := rfl

example [DecidableEq ι] :
    d.expect (fun i ↦ d.expect fun j ↦ if i = j then (1 : ℝ) else 0) = d.herfindahl :=
  d.expect_same

example : d.herfindahl < 1 ↔ ∃ i, 0 < d i ∧ d i < 1 := d.herfindahl_lt_one_iff

example [DecidableEq ι] (i : ι) : (FinDist.pure i).herfindahl = 1 := by
  simp [FinDist.herfindahl]
