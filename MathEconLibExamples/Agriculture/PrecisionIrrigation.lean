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
# Precision irrigation under a drought ration

Two fields need n + d and n - d in either order, with equal probability. Deliveries
are b + x and b - x. The entire ration 2b is dispatched. When 2b ≤ n - d and d ≥ 0,
neither field can be oversupplied. The loss is the sum of squared shortfalls.
Positive x favors the first field. True means that the first field is drier.

This example uses Kirkby and Cowgill's finite report API and the symmetric channel
from Cowgill's MathEconLibTest/Decision/Information.lean. The action here is real.
Costs and demands are illustrative. The depot and power examples assume the same
symmetric loss, without service priorities or network constraints.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.PrecisionIrrigation

open MathEconLib.Decision MathEconLib.Probability

/-- A moisture report with the same accuracy in both states. -/
def report (q : unitInterval) (state : Bool) : FinDist Bool :=
  FinDist.mixture q (FinDist.pure state) (FinDist.pure (!state))

/-- Negative squared shortfall for the two deliveries. -/
def payoff (n d b x : ℝ) (state : Bool) : ℝ :=
  let z := if state then d else -d
  0 - ((n + z - (b + x)) ^ 2 + (n - z - (b - x)) ^ 2)

/-- Each report must lead to two nonnegative deliveries. -/
def Feasible (b : ℝ) (r : Bool → ℝ) : Prop := ∀ y, -b ≤ r y ∧ r y ≤ b

/-- Under the drought condition, even the smaller need covers either delivery. -/
theorem no_oversupply {n d b : ℝ} {r : Bool → ℝ} (h : 2 * b ≤ n - d)
    (hr : Feasible b r) (y : Bool) : b + r y ≤ n - d ∧ b - r y ≤ n - d := by
  constructor <;> linarith [(hr y).1, (hr y).2]

/-- Expected loss reduction relative to dividing the ration equally. -/
def gain (n d b : ℝ) (q : unitInterval) (r : Bool → ℝ) : ℝ :=
  rulePayoff FinDist.uniform (report q) (payoff n d b) r -
    rulePayoff FinDist.uniform (report q) (payoff n d b) (fun _ => 0)

/-- The desired shift before imposing the physical limit. -/
def target (d : ℝ) (q : unitInterval) : ℝ := (2 * (q : ℝ) - 1) * d

/-- Shift toward the field reported dry, up to the available half-ration. -/
def plan (b d : ℝ) (q : unitInterval) (y : Bool) : ℝ :=
  if y then min b (target d q) else -min b (target d q)

/-- Each report contributes a quadratic improvement in its own direction. -/
theorem gain_eq (n d b : ℝ) (q : unitInterval) (r : Bool → ℝ) :
    gain n d b q r =
      r true * (2 * target d q - r true) + (-r false) * (2 * target d q + r false) := by
  simp only [gain, rulePayoff_eq_sum, signalPayoff, Fintype.sum_bool, FinDist.uniform_pmf,
    Fintype.card_bool, report, FinDist.mixture_pmf, FinDist.pure_pmf, payoff, target]
  norm_num
  ring

/-- Equal delivery is the unique best fixed split, independently of sensor accuracy. -/
theorem blind_gap (n d b x : ℝ) (q : unitInterval) :
    gain n d b q (fun _ => x) = -2 * x ^ 2 := by
  rw [gain_eq]
  ring

/-- Exact value of the proposed split relative to the best fixed split. -/
theorem plan_gain (n d b : ℝ) (q : unitInterval) :
    gain n d b q (plan b d q) =
      2 * min b (target d q) * (2 * target d q - min b (target d q)) := by
  rw [gain_eq]
  norm_num [plan]
  ring

private theorem shift_bound (b s x : ℝ) (hx : x ≤ b) :
    x * (2 * s - x) + (x - min b s) ^ 2 ≤ min b s * (2 * s - min b s) := by
  rcases le_total b s with h | h
  · rw [min_eq_left h]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx)]
  · rw [min_eq_right h]
    exact le_of_eq (by ring)

/-- Every competing rule loses at least its sum of squared deviations from the plan.
In particular, the bound applies to rules that ignore or reverse the report. -/
theorem optimal_gap {b : ℝ} (n d : ℝ) (q : unitInterval) {r : Bool → ℝ}
    (hr : Feasible b r) :
    gain n d b q r + (r true - plan b d q true) ^ 2 + (r false - plan b d q false) ^ 2 ≤
      gain n d b q (plan b d q) := by
  rw [gain_eq, plan_gain]
  have h₁ := shift_bound b (target d q) (r true) (hr true).2
  have h₂ := shift_bound b (target d q) (-r false) (by linarith [(hr false).1])
  simp only [plan, ↓reduceIte, Bool.false_eq_true]
  linarith only [h₁, h₂]

/-- The proposed rule is feasible for nonnegative water and a reliable report. -/
theorem plan_feasible {b d : ℝ} {q : unitInterval} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hq : 1 / 2 ≤ (q : ℝ)) : Feasible b (plan b d q) := by
  have ht : 0 ≤ target d q := mul_nonneg (by linarith) hd
  have hl := le_min hb ht
  have hu := min_le_left b (target d q)
  intro y
  cases y <;> simp only [plan, ↓reduceIte, Bool.false_eq_true] <;> constructor <;> linarith

/-- Annual gain over the better of hiring and equal delivery. On untreated units
the owner retains the same outside option. Each unit is a homogeneous pair of fields. -/
def surplus (units fixed fee run value x : ℝ) : ℝ :=
  (value - run) * x + max 0 (value - fee) * (units - x) - fixed -
    max 0 (value - fee) * units

/-- Ownership can break even at some feasible workload exactly up to this fixed cost.
Value is measured in money per pair, and the service price caps the ownership benefit. -/
theorem ownership_iff {units cap : ℝ} (hu : 0 ≤ units) (hc : 0 ≤ cap)
    (fixed fee run value : ℝ) :
    (∃ x ∈ Set.Icc 0 (min units cap), 0 ≤ surplus units fixed fee run value x) ↔
      fixed ≤ max 0 (min value fee - run) * min units cap := by
  have he (x : ℝ) : surplus units fixed fee run value x =
      (min value fee - run) * x - fixed := by
    unfold surplus
    rcases le_total value fee with h | h
    · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h)]
      linarith
    · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
      linarith
  have hm := le_min hu hc
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, hs⟩
    rw [he] at hs
    exact (sub_nonneg.mp hs).trans
      (mul_le_mul (le_max_right _ _) hx' hx (le_max_left _ _))
  · intro h
    rcases le_total (min value fee - run) 0 with hl | hl
    · rw [max_eq_left hl, zero_mul] at h
      exact ⟨0, ⟨le_rfl, hm⟩, by rw [he, mul_zero]; exact sub_nonneg.mpr h⟩
    · rw [max_eq_right hl] at h
      exact ⟨_, ⟨hm, le_rfl⟩, by rw [he]; exact sub_nonneg.mpr h⟩

/-- Even allowing the owner to choose any feasible report rule and workload,
the optimal plan gives the exact fixed-cost ceiling. One unit of loss costs one
monetary unit. The drought bound ensures that the losses are genuine shortfalls. -/
theorem investment_iff {units cap b d : ℝ} {q : unitInterval}
    (hu : 0 ≤ units) (hc : 0 ≤ cap) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hq : 1 / 2 ≤ (q : ℝ)) (n fixed fee run : ℝ) :
    (∃ r, Feasible b r ∧ ∃ x ∈ Set.Icc 0 (min units cap),
      0 ≤ surplus units fixed fee run (gain n d b q r) x) ↔
    fixed ≤ max 0 (min (gain n d b q (plan b d q)) fee - run) * min units cap := by
  constructor
  · rintro ⟨r, hr, hx⟩
    have hv : gain n d b q r ≤ gain n d b q (plan b d q) := by
      linarith only [optimal_gap n d q hr, sq_nonneg (r true - plan b d q true),
        sq_nonneg (r false - plan b d q false)]
    have hmin : min (gain n d b q r) fee ≤ min (gain n d b q (plan b d q)) fee :=
      min_le_min hv le_rfl
    apply ((ownership_iff hu hc fixed fee run _).mp hx).trans
    apply mul_le_mul_of_nonneg_right _ (le_min hu hc)
    exact max_le_max le_rfl (by linarith only [hmin])
  · intro h
    exact ⟨plan b d q, plan_feasible hb hd hq, (ownership_iff hu hc _ _ _ _).mpr h⟩

/-- A seven-in-eight moisture sensor. -/
def sensor : unitInterval := ⟨7 / 8, by norm_num⟩

/-- Needs are 8 and 4. At one dollar per loss unit, a 200-dollar machine with
capacity 80 on 100 pairs pays at two units of water per pair but fails at one.
The contractor charges five and operating costs one per pair. -/
theorem drought_reversal :
    (∃ r, Feasible 1 r ∧ ∃ x ∈ Set.Icc (0 : ℝ) (min 100 80),
      0 ≤ surplus 100 200 5 1 (gain 6 2 1 sensor r) x) ∧
    ¬ (∃ r, Feasible (1 / 2) r ∧ ∃ x ∈ Set.Icc (0 : ℝ) (min 100 80),
      0 ≤ surplus 100 200 5 1 (gain 6 2 (1 / 2) sensor r) x) := by
  have cert (b : ℝ) (hb : 0 ≤ b) :=
    investment_iff (units := 100) (cap := 80) (d := 2) (q := sensor)
      (by norm_num) (by norm_num) hb (by norm_num) (by norm_num [sensor]) 6 200 5 1
  rw [cert 1 (by norm_num), cert (1 / 2) (by norm_num), plan_gain, plan_gain]
  norm_num [target, sensor, min_def, max_def]

/-- A tanker splits four units between depots needing eight and four. A 75% report
saves two loss units. For a six-unit backup power budget, loads of twelve and six
and a five-in-six report give a saving of eight loss units. -/
theorem community_examples :
    gain 6 2 2 ⟨3 / 4, by norm_num⟩ (plan 2 2 ⟨3 / 4, by norm_num⟩) = 2 ∧
    gain 9 3 3 ⟨5 / 6, by norm_num⟩ (plan 3 3 ⟨5 / 6, by norm_num⟩) = 8 := by
  rw [plan_gain, plan_gain]
  norm_num [target, min_def]

end MathEconLib.Examples.PrecisionIrrigation
