/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.ReturnMechanism
public import MathEconLibExamples.Macroeconomics.GalorWeil.ReturnSteadyShape
public import MathEconLibExamples.Macroeconomics.GalorWeil.ReturnSteadyTail
public import MathEconLibExamples.Macroeconomics.GalorWeil.ReturnTable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Takeoff, return and permanent recovery

A complete history. The initial condition is exactly on a conditional
Malthusian steady state, with education and resources computed at its actual
population. Scale then changes endogenously. The return at date 5 is to the
household corner. The economy is moving at that date.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828. [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Historical

theorem history_zero : history 0 = start := rfl
-- Keep the elaborator from expanding nine exact iterates while matching dates.
attribute [local irreducible] history

theorem frontier_value : frontier P = 4 := by norm_num [frontier, P]

theorem ordered : InnovationOrder P := by
  intro e f L K he hef hL hLK
  exact ((Innovation.historical_e_increasing L).monotoneOn he (he.trans hef) hef).trans
    ((Innovation.historical_L_increasing f).monotoneOn hL.le (hL.le.trans hLK) hLK)

theorem population_cutoff (L : ℝ) (hL : 0 < L) :
    P.innov 0 L ≤ 1 ↔ L ≤ 13 / 10 := by
  change G 0 L ≤ 1 ↔ _
  simp only [G, mul_zero, zero_div, add_zero]
  rw [div_le_iff₀ (by linarith : 0 < 13 / 2 + L)]
  constructor <;> intro h <;> linarith

private theorem zero_of_box {a : Box} {s : State} (hi : Inside a s)
    (h : a.gu ≤ 1) (h0 : 0 ≤ a.gl) : s.e = 0 := by
  rw [hi.1]
  exact Return.education_corner (h0.trans hi.2.1) (hi.2.2.1.trans h)

private theorem positive_of_box {a : Box} {s : State} (hi : Inside a s)
    (h : 1 < a.gl) : 0 < s.e := by
  rw [hi.1]
  exact Return.education_active (h.trans_le hi.2.1)

private theorem low_of_box {a : Box} {s : State} {l u : ℝ}
    (hi : Inside a s) (hc : CheckIncome a l u) (hu : u < 4) :
    z P s < frontier P := by
  rw [frontier_value]
  exact (check_income hi hc).2.2.trans_lt hu

private theorem safe_inside {s : State} (hi : Inside b9 s) : Safe s := by
  have hg := hi.2.1
  have he := hi.1
  have hv : (13:ℝ) < s.g := lt_of_lt_of_le (by norm_num [b9]) hg
  refine ⟨?_, by linarith, ?_, lt_of_lt_of_le (by norm_num [b9]) hi.2.2.2.1,
    le_trans (by norm_num [b9]) hi.2.2.2.2.2.1⟩
  · rw [he]
    exact le_trans ((le_div_iff₀ (by linarith : 0 < s.g + 3)).mpr
      (by linarith) : (3:ℝ) / 4 ≤ (s.g - 1) / (s.g + 3)) (le_max_right 0 _)
  · rw [he]
    exact Return.human_capital_choice_floor (by linarith)

theorem entry : Safe (history 9) := safe_inside inside9

theorem permanent (t : ℕ) (ht : 9 ≤ t) : Safe (history t) := by
  induction t, ht using Nat.le_induction with
  | base => exact entry
  | succ t _ ih => rw [advance]; exact safe_step ih

theorem all_viable (t : ℕ) : viable P (history t) := by
  match t with
  | 0 => exact (check_income inside0 income0).1
  | 1 => exact (check_income inside1 income1).1
  | 2 => exact (check_income inside2 income2).1
  | 3 => exact (check_income inside3 income3).1
  | 4 => exact (check_income inside4 income4).1
  | 5 => exact (check_income inside5 income5).1
  | 6 => exact (check_income inside6 income6).1
  | 7 => exact (check_income inside7 income7).1
  | 8 => exact (check_income inside8 income8).1
  | t + 9 => exact safe_viable (permanent _ (by omega))

theorem household_path (t : ℕ) {w : ℝ} (hw : 0 < w) :
    P.family.IsChoice (z P (history t)) w (fun e => P.h e (rate P (history t)))
      (births P (history t)) (school P (history t)) :=
  optimal_family (all_viable t) hw

theorem modern : ModernGrowth P history :=
  safe_modern all_viable advance (eventual_Safe_of_entry advance entry)

theorem above_of_income {s : State} (v : viable P s) (he : 0 < s.e)
    (hy : frontier P < z P s) : AboveBoth P s := by
  refine ⟨v, he, lt_of_le_of_ne ?_ (fun h =>
    hy.not_ge ((consumption_at_floor_iff regular v).mp h.symm))⟩
  rw [consumption_formula regular v]
  exact le_max_left _ _

theorem past_frontier : AboveBoth P (history 4) := by
  apply above_of_income (all_viable 4) (positive_of_box inside4 (by norm_num [b4]))
  rw [frontier_value]
  exact lt_of_lt_of_le (by norm_num) (check_income inside4 income4).2.1

theorem buys_for_children (t : ℕ) : school P (history t) = (history (t + 1)).e := by
  rw [advance]
  rfl

theorem onset : (history 3).e = 0 ∧ z P (history 3) < frontier P ∧
    0 < school P (history 3) := by
  refine ⟨zero_of_box inside3 (by norm_num [b3]) (by norm_num [b3]),
    low_of_box inside3 income3 (by norm_num), ?_⟩
  rw [buys_for_children]
  exact past_frontier.2.1

theorem back : AtMalthusianCorner P (history 5) := by
  refine ⟨all_viable _, zero_of_box inside5 (by norm_num [b5]) (by norm_num [b5]),
    consumption_at_floor regular (all_viable _) (low_of_box inside5 income5 (by norm_num)).le, ?_⟩
  rw [buys_for_children]
  exact zero_of_box inside6 (by norm_num [b6]) (by norm_num [b6])

theorem not_stationary : ¬ conditionalFixed P (history 5) := by
  intro hc
  have hg : (history 6).g = (history 5).g := by rw [show history 6 = _ from advance 5]; exact hc.2.1
  have hb : b6.gu < b5.gl := by norm_num [b5, b6]
  exact (lt_of_le_of_lt inside6.2.2.1 (hb.trans_le inside5.2.1)).ne hg

theorem restarted : (history 6).e = 0 ∧ z P (history 6) < frontier P ∧
    0 < school P (history 6) := by
  refine ⟨zero_of_box inside6 (by norm_num [b6]) (by norm_num [b6]),
    low_of_box inside6 income6 (by norm_num), ?_⟩
  rw [buys_for_children]
  exact positive_of_box inside7 (by norm_num [b7])

theorem still_at_floor : (0 < (history 7).e ∧ consumption P (history 7) = P.c) ∧
    (0 < (history 8).e ∧ consumption P (history 8) = P.c) :=
  ⟨⟨positive_of_box inside7 (by norm_num [b7]),
     consumption_at_floor regular (all_viable _) (low_of_box inside7 income7 (by norm_num)).le⟩,
   ⟨positive_of_box inside8 (by norm_num [b8]),
     consumption_at_floor regular (all_viable _) (low_of_box inside8 income8 (by norm_num)).le⟩⟩

/-- The general two-generation test, instantiated along the optimizing path. -/
theorem return_test :
    rate P (history 4) ≤ 1 ∧
    returnFertilityCutoff P (history 4) (frontier P) ≤ P.γ / P.q ∧
    P.γ / P.q < returnFertilityCutoff P (history 4) P.c ∧
    P.γ / P.q * (history 4).L ≤ 13 / 10 :=
  (corner_after_boom_iff regular school_cutoff population_cutoff past_frontier).mp
    (by rw [← advance]; exact back)

/-- A small onset cohort and a large fertility rebound occur at different dates. -/
theorem fertility_reversal :
    births P (history 3) < P.q / P.γ ∧ P.q / P.γ < 1 / (1 + 1) ∧
    births P (history 4) = P.γ / P.q := by
  have hs : AboveBoth P (step P (history 3)) := by rw [← advance]; exact past_frontier
  have hd : AtMalthusianCorner P (step P (history 4)) := by rw [← advance]; exact back
  have hc : AtMalthusianCorner P (step P (step P (history 3))) := by
    rw [← advance]; exact hd
  have hf := fast_return regular school_cutoff ordered (by norm_num) (by norm_num [P])
    (all_viable 3) onset.1 hs hc
  exact ⟨hf.1, hf.2.1, rebound_fertility regular past_frontier hd⟩

/-- No shocks, changes in primitives, exogenous dates of regime change or
assumptions of eventual viability are used in this history. -/
theorem takeoff_return_recovery :
    conditionalFixed P (history 0) ∧ AtMalthusianCorner P (history 0) ∧
    (∀ t, viable P (history t)) ∧
    (history 3).e = 0 ∧ 0 < school P (history 3) ∧ AboveBoth P (history 4) ∧
    AtMalthusianCorner P (history 5) ∧ ¬ conditionalFixed P (history 5) ∧
    z P (history 5) < frontier P ∧
    (history 6).e = 0 ∧ 0 < school P (history 6) ∧
    (∀ t ≥ 9, AboveBoth P (history t)) ∧ ModernGrowth P history := by
  have h0 : AtMalthusianCorner P start := ⟨start_properties.1, start_properties.2.1,
    consumption_at_floor regular start_properties.1 start_properties.2.2.2.1.le,
    start_properties.2.2.2.2.1⟩
  rw [history_zero]
  refine ⟨start_conditionalFixed, h0, all_viable, onset.1, onset.2.2, past_frontier,
    back, not_stationary, low_of_box inside5 income5 (by norm_num),
    restarted.1, restarted.2.2, ?_, modern⟩
  intro t ht
  have h := permanent t ht
  exact above_of_income (all_viable t) (by linarith [h.1]) (safe_income h)

end MathEconLibExamples.Macroeconomics.GalorWeil.Historical
end
