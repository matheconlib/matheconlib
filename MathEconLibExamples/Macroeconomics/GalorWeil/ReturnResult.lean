/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.ReturnHistory
public import MathEconLibExamples.Macroeconomics.GalorWeil.ReturnStability
public import MathEconLibExamples.Macroeconomics.GalorWeil.ReturnStationary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The historical trajectory and its exact calendars

A constructed example for the endogenous-population system in Sections I–II.
The calendar is a consequence of the laws of motion, with no dated shocks.
This is a mathematical possibility result. It supplies no empirical calibration.

* `corner_next_iff` in `ReturnEpoch` tests entry into
  the joint corner. The independent test in `ReturnStationary` also requires a
  conditional steady state. At date 5 only the first test passes.
* `ReturnHistory` verifies every household optimum and the entire path. Schooling
  starts at date 3. Adults have schooling and consumption above subsistence at
  date 4. Both generations have zero education and consumption binds at date 5.
  Schooling restarts at date 6. Consumption is above its floor from date 9 onward.
* Population affects innovation here. Under the temporary scale-independence
  assumption A3 the schooling reversal is impossible. The conditional starting
  resource fixed point is locally unstable when scale and education are frozen.

The trajectory and these dates are derived here. The article supplies the model.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828. [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Historical
attribute [local irreducible] history

private theorem early_corner {t : ℕ} {a d : Box} {l u : ℝ}
    (h : Inside a (history t)) (h' : Inside d (history (t + 1)))
    (hc : CheckIncome a l u) (h₁ : a.gu ≤ 1) (h₂ : d.gu ≤ 1)
    (hu : u < 4) : AtMalthusianCorner P (history t) := by
  have hi := check_income h hc
  have hlow : z P (history t) ≤ frontier P := by
    rw [frontier_value]
    exact hi.2.2.trans hu.le
  refine ⟨hi.1, ?_, consumption_at_floor regular hi.1 hlow, ?_⟩
  · rw [h.1]
    exact Return.education_corner hi.1.2.1 (h.2.2.1.trans h₁)
  · rw [buys_for_children, h'.1]
    exact Return.education_corner (all_viable _).2.1 (h'.2.2.1.trans h₂)

/-- All dates at which both generations receive zero education and current
consumption binds. Date 3 and date 6 buy schooling while still at the floor. -/
theorem corner_calendar (t : ℕ) :
    AtMalthusianCorner P (history t) ↔ t ≤ 2 ∨ t = 5 := by
  match t with
  | 0 => exact iff_of_true takeoff_return_recovery.2.1 (by decide)
  | 1 =>
    exact iff_of_true
      (early_corner inside1 inside2 income1 (by norm_num [b1]) (by norm_num [b2]) (by norm_num))
      (by decide)
  | 2 =>
    exact iff_of_true
      (early_corner inside2 inside3 income2 (by norm_num [b2]) (by norm_num [b3]) (by norm_num))
      (by decide)
  | 3 => exact iff_of_false (fun h => onset.2.2.ne' h.2.2.2) (by decide)
  | 4 => exact iff_of_false (fun h => past_frontier.2.1.ne' h.2.1) (by decide)
  | 5 => exact iff_of_true back (by decide)
  | 6 => exact iff_of_false (fun h => restarted.2.2.ne' h.2.2.2) (by decide)
  | 7 => exact iff_of_false (fun h => still_at_floor.1.1.ne' h.2.1) (by decide)
  | 8 => exact iff_of_false (fun h => still_at_floor.2.1.ne' h.2.1) (by decide)
  | t + 9 =>
    have he := (permanent (t + 9) (by omega)).1
    exact iff_of_false (fun h => (by linarith [h.2.1] : False)) (by omega)

/-- The first and last exits from the consumption floor are four and nine.
A binding floor alone would date the relapse too broadly. -/
theorem consumption_calendar (t : ℕ) :
    P.c < consumption P (history t) ↔ t = 4 ∨ 9 ≤ t := by
  have halt (j : ℕ) (hj : j ≤ 2 ∨ j = 5) :=
    ((corner_calendar j).mpr hj).2.2.1
  match t with
  | 0 => rw [halt 0 (by decide)]; simp
  | 1 => rw [halt 1 (by decide)]; simp
  | 2 => rw [halt 2 (by decide)]; simp
  | 3 => rw [consumption_at_floor regular (all_viable 3) onset.2.1.le]; simp
  | 4 => exact iff_of_true past_frontier.2.2 (by decide)
  | 5 => rw [halt 5 (by decide)]; simp
  | 6 => rw [consumption_at_floor regular (all_viable 6) restarted.2.1.le]; simp
  | 7 => rw [still_at_floor.1.2]; simp
  | 8 => rw [still_at_floor.2.2]; simp
  | t + 9 =>
    have h := permanent (t + 9) (by omega)
    exact iff_of_true (above_of_income (all_viable _) (by linarith [h.1])
      (safe_income h)).2.2 (by omega)

/-- The onset cohort almost disappears. The next, slack generation then
chooses the maximum number of children, exactly γ/q. -/
theorem magnitude :
    10006 / 10000 < z P (history 3) ∧ z P (history 3) < 10008 / 10000 ∧
    15 / 1000 < births P (history 3) ∧ births P (history 3) < 16 / 1000 ∧
    births P (history 4) = 2500 / 151 ∧
    11 < z P (history 4) ∧ 36 / 10 < z P (history 5) ∧ z P (history 5) < 37 / 10 := by
  have hz := (check_income inside3 income3).2
  have hn := (check_step inside3 income3 edge3).2
  have h4 := (check_income inside4 income4).2
  have h5 := (check_income inside5 income5).2
  refine ⟨lt_of_lt_of_le ?_ hz.1, lt_of_le_of_lt hz.2 ?_, lt_of_lt_of_le ?_ hn.1,
    lt_of_le_of_lt hn.2 ?_, fertility_reversal.2.2.trans ?_,
    lt_of_lt_of_le ?_ h4.1, lt_of_lt_of_le ?_ h5.1, lt_of_le_of_lt h5.2 ?_⟩ <;>
    norm_num [P]

end MathEconLibExamples.Macroeconomics.GalorWeil.Historical
end
