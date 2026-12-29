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

example [Nonempty ι] (h : ℝ) :
    (∃ z : FinDist ι, z.herfindahl = h) ↔ h ∈ Set.Icc (Fintype.card ι : ℝ)⁻¹ 1 :=
  FinDist.exists_herfindahl_eq_iff h

example [DecidableEq ι] (h : ℝ) :
    (∃ (n : ℕ) (z : FinDist (ι × Fin (n + 1))),
      z.map Prod.fst = d ∧ z.herfindahl = h) ↔ 0 < h ∧ h ≤ d.herfindahl :=
  d.exists_map_herfindahl_iff h

example {κ τ : Type*} [Fintype κ] [Fintype τ] [DecidableEq κ] [DecidableEq τ]
    (f : ι → κ) (g : κ → τ) : (d.map f).map g = d.map (g ∘ f) :=
  d.map_map f g

example {κ V : Type*} [Fintype κ] [AddCommMonoid V] [Module ℝ V] (f : ι → κ → V) :
    d.expect (fun a ↦ ∑ i, f a i) = ∑ i, d.expect (fun a ↦ f a i) :=
  d.expect_sum f
