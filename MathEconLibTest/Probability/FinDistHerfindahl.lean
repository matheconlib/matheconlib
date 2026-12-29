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
  exact ((FinDist.pure i).herfindahl_eq_one_iff).2 ⟨i, rfl⟩

example : (Fintype.card ι : ℝ)⁻¹ ≤ d.herfindahl := d.inv_card_le_herfindahl

example [Nonempty ι] : d.herfindahl = (Fintype.card ι : ℝ)⁻¹ ↔ d = FinDist.uniform :=
  d.herfindahl_eq_inv_card_iff

example {κ : Type*} [Fintype κ] [DecidableEq κ] (f : ι → κ) :
    d.herfindahl ≤ (d.map f).herfindahl :=
  d.herfindahl_le_map f

/-- Four equal plants grouped into two equal firms. -/
example :
    let z : FinDist (Bool × Bool) := FinDist.uniform
    z.herfindahl = 1 / 4 ∧ (z.map Prod.fst).herfindahl = 1 / 2 := by
  dsimp only
  rw [FinDist.herfindahl_uniform, FinDist.herfindahl_map]
  norm_num [FinDist.expect, Fintype.sum_prod_type, Fintype.sum_bool]

example {κ : ι → Type*} [DecidableEq ι] [∀ i, Fintype (κ i)]
    (p : ∀ i, FinDist (κ i)) (g : ∀ i, κ i → ℝ) :
    (FinDist.productD p).expect (fun v ↦ ∏ i, g i (v i)) = ∏ i, (p i).expect (g i) :=
  FinDist.expect_productD_prod p g
