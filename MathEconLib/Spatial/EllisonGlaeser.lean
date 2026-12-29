/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLib.Probability.FinDist.Herfindahl
import Mathlib.Tactic.Ring

/-!
# Geographic concentration from observed shares

The Ellison–Glaeser statistic takes an economy-wide distribution of employment across
regions, the corresponding industry distribution and a plant Herfindahl index on
the unit scale. A second entry point aggregates plant-level records. Both apply to
observed data without assuming any location model.

Glenn Ellison and Edward L. Glaeser (1997), *Geographic Concentration in U.S. Manufacturing
Industries: A Dartboard Approach*, JPE 105(5), 889–927, equation (5).
[DOI: 10.1086/262098](https://doi.org/10.1086/262098).
-/

@[expose] public section
noncomputable section

open MathEconLib.Probability

namespace MathEconLib.Spatial.EllisonGlaeser

variable {R P : Type*} [Fintype R] [Fintype P]

/-- Raw concentration G is the sum of squared gaps between industry shares y
and the economy-wide benchmark x. -/
def raw (x y : FinDist R) : ℝ := ∑ i, (y i - x i) ^ 2

/-- Equation (5) uses only regional shares and the plant concentration h.
A positive denominator requires x.herfindahl < 1 and h < 1. Lean returns zero
for division by zero. The separate condition 0 < h ≤ y.herfindahl characterizes
feasibility of the observed data when plant counts may vary, by
`FinDist.exists_map_herfindahl_iff`. A fixed count can further restrict h. -/
def index (x y : FinDist R) (h : ℝ) : ℝ :=
  (raw x y - (1 - x.herfindahl) * h) / ((1 - x.herfindahl) * (1 - h))

/-- For a uniform regional benchmark, raw concentration is exactly the industry's
excess Herfindahl index over the equal-share minimum. -/
theorem raw_uniform [Nonempty R] (y : FinDist R) :
    raw FinDist.uniform y = y.herfindahl - (Fintype.card R : ℝ)⁻¹ :=
  y.herfindahl_sub_inv_card.symm

/-- With dispersion in both margins, the adjusted index determines raw concentration. -/
theorem index_eq_iff {x y : FinDist R} {h g : ℝ}
    (hx : x.herfindahl < 1) (hh : h < 1) :
    index x y h = g ↔ raw x y = (1 - x.herfindahl) * (g + (1 - g) * h) := by
  rw [index, div_eq_iff (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hh)).ne', sub_eq_iff_eq_add]
  ring_nf

/-- Plant-level data determine industry shares by grouping employment by location. -/
def ofLocations [DecidableEq R] (x : FinDist R) (z : FinDist P) (v : P → R) : ℝ :=
  index x (z.map v) z.herfindahl

/-- Plant records satisfy the aggregate feasibility bounds before any assumption
about dispersion or the mechanism that determined locations. -/
theorem ofLocations_feasible [DecidableEq R] (z : FinDist P) (v : P → R) :
    0 < z.herfindahl ∧ z.herfindahl ≤ (z.map v).herfindahl :=
  ⟨z.herfindahl_pos, z.herfindahl_le_map v⟩

/-- Positive denominator is equivalent to dispersion of both the regional benchmark
and the plant size distribution. Zero-weight regions or plants are allowed. -/
theorem denominator_pos_iff (x : FinDist R) (z : FinDist P) :
    0 < (1 - x.herfindahl) * (1 - z.herfindahl) ↔
      (∃ i, 0 < x i ∧ x i < 1) ∧ (∃ j, 0 < z j ∧ z j < 1) := by
  rw [← x.herfindahl_lt_one_iff, ← z.herfindahl_lt_one_iff, mul_pos_iff]
  simp [sub_pos, not_lt.mpr x.herfindahl_le_one]

end MathEconLib.Spatial.EllisonGlaeser
