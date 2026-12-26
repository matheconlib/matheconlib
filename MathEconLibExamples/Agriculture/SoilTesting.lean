/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Decision.Information
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Soil testing and variable-rate fertilizer

On an acre sampled uniformly from two equally common soil types, the grower chooses one
or two increments at four dollars each. The first earns sixteen dollars gross. The second
earns sixteen on deficient soil and zero otherwise. The synthetic example assumes risk
neutrality, no interactions between acres and a common per-acre cost for using the map.

The information comparison uses Blackwell (1953), https://doi.org/10.1214/aoms/1177729032,
through the finite decision API of Robert Kirkby and Bo Cowgill. The binary channel and
its composition follow Cowgill's test in MathEconLibTest/Decision/Information.lean.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.SoilTesting

open MathEconLib.Decision MathEconLib.Probability

/-- Value of choosing the rate after the report, relative to the best uniform rate. -/
def premium {Θ Y A : Type*} [Fintype Θ] [Fintype Y] [Fintype A] [Nonempty A]
    (π : FinDist Θ) (P : Θ → FinDist Y) (u : A → Θ → ℝ) : ℝ :=
  decisionValue π P u - decisionValue π (fun _ => FinDist.pure ()) u

/-- Postprocessing a map cannot increase the break-even fee for acting on it. -/
theorem premium_garble_le {Θ Y Z A : Type*} [Fintype Θ] [Fintype Y] [Fintype Z]
    [Fintype A] [Nonempty A] (π : FinDist Θ) (P : Θ → FinDist Y) (u : A → Θ → ℝ)
    (M : Y → FinDist Z) :
    premium π (fun θ => FinDist.finMixture (P θ) M) u ≤ premium π P u := by
  unfold premium
  linarith only [decisionValue_garble_le π P u M]

/-- A true state means deficient soil. A true action means two increments. -/
def profit (high deficient : Bool) : ℝ :=
  if high then (if deficient then 24 else 8) else 12

/-- Report the correct soil type with probability q in either state. -/
def test (q : unitInterval) (soil : Bool) : FinDist Bool :=
  FinDist.mixture q (FinDist.pure soil) (FinDist.pure (!soil))

private theorem best (f : Bool → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f false) (f true) := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro a _
    cases a
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup' f (Finset.mem_univ false))
      (Finset.le_sup' f (Finset.mem_univ true))

/-- The best uniform plan uses the higher rate, earning sixteen dollars per acre. -/
theorem uniform_value :
    decisionValue FinDist.uniform (fun _ => FinDist.pure ()) profit = 16 := by
  rw [decisionValue, Fintype.sum_unique, best]
  norm_num [signalPayoff, Fintype.sum_bool, FinDist.uniform_pmf, Fintype.card_bool,
    FinDist.pure_pmf, profit, max_def]

private theorem score (q : unitInterval) (y a : Bool) :
    signalPayoff FinDist.uniform (test q) profit y a =
      if a then (if y then 4 + 8 * (q : ℝ) else 12 - 8 * (q : ℝ)) else 6 := by
  cases y <;> cases a <;>
    simp only [signalPayoff, Fintype.sum_bool, FinDist.uniform_pmf, Fintype.card_bool,
      test, FinDist.mixture_pmf, FinDist.pure_pmf, profit] <;>
    norm_num <;> ring

/-- Exact willingness to pay for the test and variable application together. -/
theorem premium_eq (q : unitInterval) (hq : 1 / 2 ≤ (q : ℝ)) :
    premium FinDist.uniform (test q) profit = max 0 (8 * (q : ℝ) - 6) := by
  rw [premium, uniform_value]
  simp only [decisionValue, Fintype.sum_bool, best, score, ↓reduceIte, Bool.false_eq_true]
  rw [max_eq_right (show (6 : ℝ) ≤ 4 + 8 * (q : ℝ) by linarith)]
  rcases le_total (q : ℝ) (3 / 4) with h | h
  · rw [max_eq_right (show (6 : ℝ) ≤ 12 - 8 * (q : ℝ) by linarith),
      max_eq_left (show 8 * (q : ℝ) - 6 ≤ 0 by linarith)]
    ring
  · rw [max_eq_left (show 12 - 8 * (q : ℝ) ≤ 6 by linarith),
      max_eq_right (show 0 ≤ 8 * (q : ℝ) - 6 by linarith)]
    ring

/-- The uniform high rate and following the report both attain the optimum at 75%. -/
theorem optimal_rules (q : unitInterval) (hq : 1 / 2 ≤ (q : ℝ)) :
    (rulePayoff FinDist.uniform (test q) profit (fun _ => true) =
      decisionValue FinDist.uniform (test q) profit ↔ (q : ℝ) ≤ 3 / 4) ∧
    (rulePayoff FinDist.uniform (test q) profit id =
      decisionValue FinDist.uniform (test q) profit ↔ 3 / 4 ≤ (q : ℝ)) := by
  have hv := premium_eq q hq
  rw [premium, uniform_value] at hv
  simp only [rulePayoff_eq_sum, Fintype.sum_bool, id_eq, score, ↓reduceIte,
    Bool.false_eq_true]
  rcases le_total (8 * (q : ℝ) - 6) 0 with h | h
  · rw [max_eq_left h] at hv
    constructor <;> constructor <;> intro ha <;> linarith
  · rw [max_eq_right h] at hv
    constructor <;> constructor <;> intro ha <;> linarith

/-- At positive total fee, how accurate must a map be to cover its cost? -/
theorem pays_iff (q : unitInterval) (hq : 1 / 2 ≤ (q : ℝ)) {fee : ℝ} (hf : 0 < fee) :
    decisionValue FinDist.uniform (fun _ => FinDist.pure ()) profit ≤
      decisionValue FinDist.uniform (test q) profit - fee ↔ (fee + 6) / 8 ≤ (q : ℝ) := by
  have hv := premium_eq q hq
  unfold premium at hv
  rcases le_total (8 * (q : ℝ) - 6) 0 with h | h
  · rw [max_eq_left h] at hv
    constructor <;> intro ha <;> linarith
  · rw [max_eq_right h] at hv
    constructor <;> intro ha <;> linarith

/-- The original lab classifies seven acres in eight correctly in expectation. -/
def lab : unitInterval := ⟨7 / 8, by norm_num⟩

/-- The map retains a report with probability five sixths. -/
def retain : unitInterval := ⟨5 / 6, by norm_num⟩

/-- Accuracy after state-independent report flipping. -/
def coarse : unitInterval := ⟨3 / 4, by norm_num⟩

/-- The actual garbling kernel, checked state by state. -/
theorem flip_lab :
    (fun θ => FinDist.finMixture (test lab θ) (test retain)) = test coarse := by
  funext θ
  apply FinDist.ext
  intro z
  cases θ <;> cases z <;>
    simp only [FinDist.finMixture_pmf, Fintype.sum_bool, test, FinDist.mixture_pmf,
      FinDist.pure_pmf] <;>
    norm_num [lab, retain, coarse]

/-- Blackwell comparison and its exact monetary effect. The degraded report still
predicts soil type but loses the entire one-dollar per-acre premium. -/
theorem map_comparison :
    premium FinDist.uniform (test coarse) profit ≤ premium FinDist.uniform (test lab) profit ∧
    premium FinDist.uniform (test lab) profit = 1 ∧
    premium FinDist.uniform (test coarse) profit = 0 := by
  have h := premium_garble_le FinDist.uniform (test lab) profit (test retain)
  rw [flip_lab] at h
  refine ⟨h, ?_, ?_⟩
  · rw [premium_eq lab (by norm_num [lab])]
    norm_num [lab, max_def]
  · rw [premium_eq coarse (by norm_num [coarse])]
    norm_num [coarse, max_def]

/-- Even perfect classification cannot justify spending more than two dollars
per acre under this soil mix and response table. -/
theorem perfect_ceiling {Y : Type*} [Fintype Y] (P : Bool → FinDist Y) :
    premium FinDist.uniform P profit ≤ 2 := by
  have h := decisionValue_le_perfect FinDist.uniform P profit
  have hp : decisionValue FinDist.uniform (fun θ => FinDist.pure θ) profit = 18 := by
    simp only [decisionValue, Fintype.sum_bool, best]
    norm_num [signalPayoff, Fintype.sum_bool, FinDist.uniform_pmf, Fintype.card_bool,
      FinDist.pure_pmf, profit, max_def]
  rw [premium, uniform_value]
  linarith only [h, hp]

/-- When three quarters of acres are deficient, the same lab report is worth
nothing. Even after a negative report, applying two increments still pays. -/
theorem prevalence_matters :
    premium (FinDist.mixture coarse (FinDist.pure true) (FinDist.pure false))
      (test lab) profit = 0 := by
  unfold premium
  simp only [decisionValue, Fintype.sum_bool, Fintype.sum_unique, best]
  simp only [signalPayoff, Fintype.sum_bool, test, FinDist.mixture_pmf, FinDist.pure_pmf]
  norm_num [lab, coarse, profit, max_def]

/-- For positive fixed costs and usable acreage, buying must clear two hurdles.
The contractor's fee and the information premium must both cover average cost.
The latter condition gives an exact accuracy threshold for the soil test. -/
theorem ownership_iff (q : unitInterval) (hq : 1 / 2 ≤ (q : ℝ))
    {acres fixed run : ℝ} (ha : 0 < acres) (hf : 0 < fixed) (hr : 0 ≤ run) (fee : ℝ) :
    fixed ≤ max 0 (min (premium FinDist.uniform (test q) profit) fee - run) * acres ↔
      (run + fixed / acres + 6) / 8 ≤ (q : ℝ) ∧ run + fixed / acres ≤ fee := by
  have hp := div_pos hf ha
  have ht := add_pos_of_nonneg_of_pos hr hp
  rw [premium_eq q hq, ← div_le_iff₀ ha, le_max_iff, or_iff_right (not_le.mpr hp)]
  have hsub (x : ℝ) : fixed / acres ≤ x - run ↔ run + fixed / acres ≤ x := by
    constructor <;> intro h <;> linarith
  rw [hsub, le_min_iff, le_max_iff, or_iff_right (not_le.mpr ht)]
  constructor <;> rintro ⟨h, hfee⟩ <;> exact ⟨by linarith, hfee⟩

end MathEconLib.Examples.SoilTesting
