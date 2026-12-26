/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ForMathlib.Optimization.QuadraticKnapsack
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Liquidation under participation caps

A trader must sell a fixed order of `5` shares over three periods. The trader is risk-neutral and
pays expected temporary impact `η k * (v k) ^ 2` for selling `v k` shares in period `k`, with known
coefficients `η = (1, 2, 2)`, and a participation cap limits the sales to `c = (1, 10, 10)`. This
is the continuous quadratic knapsack of `QuadraticKnapsack`.

The multiplier `μ = 4` certifies the schedule `(1, 2, 2)` at cost `17`; the first cap binds
(`schedule_isOptimal`), and no other schedule is optimal (`eq_schedule_of_isOptimal`). On the two
slack periods, `η k * v k = 4`, half the common marginal cost `2 * η k * v k = 8`.

The feasible schedule `(0, 5/2, 5/2)` costs `25`. The exact loss identity `cost_sub_cost_eq` splits
the gap `8` into `2` from the weighted squared distance and `6` from the binding cap
(`alternative_gap`). Uniform slicing `(5/3, 5/3, 5/3)` breaks the first cap.

With two periods, coefficients `(1, 2)`, slack caps `(3, 3)` and target `3`, uniform slicing is
feasible (`uniform_isFeasible`) but not optimal (`uniform_not_isOptimal`), since the slack
periods have different coefficients.

This is a capped, period-dependent adaptation of Almgren and Chriss (2001, §1.5 and §2.1). Their
constant-coefficient baseline has a uniform optimum. Risk aversion, permanent and transient impact,
and price dynamics are not modeled.

## References

Robert Almgren and Neil Chriss (2001), *Optimal execution of portfolio transactions*,
*Journal of Risk* **3**(2), 5–39.
[DOI: 10.21314/JOR.2001.041](https://doi.org/10.21314/JOR.2001.041).
-/

@[expose] public noncomputable section

namespace MathEconLib.LiquidationExample

open QuadraticKnapsack

/-- Temporary-impact coefficients of the three periods. -/
def impact : Fin 3 → ℝ := ![1, 2, 2]

/-- Participation caps of the three periods; the first one binds. -/
def caps : Fin 3 → ℝ := ![1, 10, 10]

/-- The optimal schedule. -/
def schedule : Fin 3 → ℝ := ![1, 2, 2]

/-- A feasible schedule that leaves the first period unused. -/
def alternative : Fin 3 → ℝ := ![0, 5 / 2, 5 / 2]

theorem impact_pos : ∀ k, 0 < impact k := by
  intro k; fin_cases k <;> norm_num [impact]

theorem caps_nonneg : ∀ k, 0 ≤ caps k := by
  intro k; fin_cases k <;> norm_num [caps]

theorem clipped_four : clipped impact caps 4 = schedule := by
  funext k; fin_cases k <;> norm_num [clipped_apply, impact, caps, schedule]

theorem sum_schedule : ∑ k, schedule k = 5 := by
  norm_num [schedule, Fin.sum_univ_three]

/-- The multiplier `4` certifies that `(1, 2, 2)` is optimal. -/
theorem schedule_isOptimal : IsOptimal impact caps 5 schedule := by
  rw [← clipped_four]
  exact isOptimal_clipped impact_pos caps_nonneg (by norm_num) (clipped_four ▸ sum_schedule)

/-- `(1, 2, 2)` is the only optimal schedule. -/
theorem eq_schedule_of_isOptimal {v : Fin 3 → ℝ} (hv : IsOptimal impact caps 5 v) :
    v = schedule := by
  obtain ⟨w, -, hw⟩ := existsUnique_isOptimal impact_pos caps_nonneg (X := 5) (by norm_num)
    (by norm_num [caps, Fin.sum_univ_three])
  exact (hw v hv).trans (hw schedule schedule_isOptimal).symm

/-- On the slack periods, `η k * v k` equals the multiplier `4`, half the marginal cost. -/
theorem impact_mul_schedule_slack : impact 1 * schedule 1 = 4 ∧ impact 2 * schedule 2 = 4 := by
  norm_num [impact, schedule]

theorem cost_schedule : cost impact schedule = 17 := by
  norm_num [cost, Fin.sum_univ_three, impact, schedule]

theorem alternative_isFeasible : IsFeasible caps 5 alternative := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · fin_cases k <;> norm_num [alternative]
  · fin_cases k <;> norm_num [alternative, caps]
  · norm_num [alternative, Fin.sum_univ_three]

theorem cost_alternative : cost impact alternative = 25 := by
  norm_num [cost, Fin.sum_univ_three, impact, alternative]

/-- **The certificate at work.** The gap `8` is `2` from weighted squared distance plus `6` from
the binding cap, read off the exact loss identity at multiplier `4`. -/
theorem alternative_gap :
    cost impact alternative - cost impact schedule = 8 ∧
      ∑ k, impact k * (alternative k - schedule k) ^ 2 = 2 ∧
      2 * ∑ k, (4 - impact k * schedule k) * (schedule k - alternative k) = 6 := by
  have hid := cost_sub_cost_eq impact schedule alternative 4
    (alternative_isFeasible.2.2.trans sum_schedule.symm)
  have hsq : ∑ k, impact k * (alternative k - schedule k) ^ 2 = 2 := by
    norm_num [Fin.sum_univ_three, impact, alternative, schedule]
  have hmul : 2 * ∑ k, (4 - impact k * schedule k) * (schedule k - alternative k) = 6 := by
    norm_num [Fin.sum_univ_three, impact, alternative, schedule]
  exact ⟨by rw [hid, hsq, hmul]; norm_num, hsq, hmul⟩

/-- Uniform slicing breaks the binding cap. -/
theorem uniform_not_isFeasible : ¬ IsFeasible caps 5 (fun _ ↦ 5 / 3) := by
  rintro ⟨-, hcap, -⟩
  have := hcap 0
  norm_num [caps] at this

/-- With two periods, slack caps `(3, 3)` and target `3`, uniform slicing is feasible. -/
theorem uniform_isFeasible : IsFeasible (![3, 3] : Fin 2 → ℝ) 3 (fun _ ↦ 3 / 2) := by
  refine ⟨fun _ ↦ by norm_num, fun k ↦ ?_, ?_⟩
  · fin_cases k <;> norm_num
  · norm_num [Fin.sum_univ_two]

/-- With two periods of different coefficients and slack caps, uniform slicing is not optimal. -/
theorem uniform_not_isOptimal :
    ¬ IsOptimal (![1, 2] : Fin 2 → ℝ) ![3, 3] 3 (fun _ ↦ 3 / 2) :=
  not_isOptimal_const (fun k ↦ by fin_cases k <;> norm_num) (by norm_num) (i := 0) (j := 1)
    (by norm_num) (by norm_num) (by norm_num)

end MathEconLib.LiquidationExample
