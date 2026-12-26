/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Reclaimed water versus desalination

Demand and treated effluent are fixed for one period. Eligible users can substitute one unit
of reclaimed water for one unit of desalinated supply. The utility must leave a minimum discharge
downstream. Costs include delivery. The fixed charge is paid whenever the plant is installed.
-/

@[expose] public section

namespace MathEconLib.WaterReuse

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Maximum substitution after reserving the required discharge. -/
def usable (capacity eligible effluent reserve : K) : K :=
  min capacity (min eligible (effluent - reserve))

/-- A feasible dispatch that weakly beats supplying all demand from desalination. -/
def Viable (demand capacity eligible effluent reserve desal reuse fixed : K) : Prop :=
  ∃ x, 0 ≤ x ∧ x ≤ capacity ∧ x ≤ eligible ∧ x ≤ demand ∧ reserve ≤ effluent - x ∧
    fixed + reuse * x + desal * (demand - x) ≤ desal * demand

variable {d k n w e c r f : K}

/-- Sharp investment ceiling. If reuse costs more per unit the best dispatch is zero. -/
theorem viable_iff (hk : 0 ≤ k) (hn : 0 ≤ n) (hd : n ≤ d) (he : e ≤ w) :
    Viable d k n w e c r f ↔ f ≤ max (c - r) 0 * usable k n w e := by
  have hu : 0 ≤ usable k n w e :=
    le_min hk (le_min hn (sub_nonneg.mpr he))
  constructor
  · rintro ⟨x, hx, hcap, hel, _, hflow, hcost⟩
    have hvol : x ≤ usable k n w e := le_min hcap (le_min hel (le_sub_comm.mp hflow))
    have hs : f ≤ (c - r) * x := by linarith only [hcost]
    exact hs.trans (mul_le_mul (le_max_left _ _) hvol hx (le_max_right _ _))
  · intro h
    rcases le_total r c with hr | hr
    · rw [max_eq_left (sub_nonneg.mpr hr)] at h
      have hcap : usable k n w e ≤ k := min_le_left _ _
      have hel : usable k n w e ≤ n := (min_le_right _ _).trans (min_le_left _ _)
      have hflow : usable k n w e ≤ w - e := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨_, hu, hcap, hel, hel.trans hd, le_sub_comm.mp hflow, by linarith only [h]⟩
    · rw [max_eq_right (sub_nonpos.mpr hr), zero_mul] at h
      exact ⟨0, le_rfl, hk, hn, hn.trans hd, by simpa using he, by simpa using h⟩

/-- Positive fixed cost and positive usable volume give an exact electricity price cutoff.
The desalination process consumes strictly more electricity per unit. -/
theorem electricity_iff (hk : 0 ≤ k) (hn : 0 ≤ n) (hd : n ≤ d) (he : e ≤ w)
    (hf : 0 < f) (hu : 0 < usable k n w e) {a b : K} (hab : b < a) (price : K) :
    Viable d k n w e (c + a * price) (r + b * price) f ↔
      (f / usable k n w e - (c - r)) / (a - b) ≤ price := by
  rw [viable_iff hk hn hd he, ← div_le_iff₀ hu, le_max_iff, div_le_iff₀ (sub_pos.mpr hab)]
  have hp := div_pos hf hu
  constructor
  · rintro (h | h)
    · linarith only [h]
    · exact (not_le_of_gt hp h).elim
  · intro h
    left
    linarith only [h]

-- A downstream floor of 35 leaves only 25 units. Saving two per unit supports 50.
example (f : ℚ) : Viable 100 50 40 60 35 5 3 f ↔ f ≤ 50 := by
  rw [viable_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [usable]

-- Even an expensive alternative cannot justify a positive outlay with no usable water.
example : ¬ Viable (100 : ℚ) 50 40 60 60 1000 1 1 := by
  rw [viable_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [usable]

end MathEconLib.WaterReuse
