/-
Copyright (c) 2026 Feng Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Feng Lin
-/
module

public import MathEconLib.Spatial.Gravity

/-!
# The trade equations with a few locations

Three checks of the trade equations under counting measure:

* two origins and three destinations with two closed routes, at `ϕ = 1`;
* two cities with trade costs, through `TradeCosts.kernel`, at `ϕ = 1`;
* two cities that trade only with themselves, at any elasticity `ϕ ≠ 0`.
-/

@[expose] public section

open MathEconLib.Spatial.Gravity MeasureTheory

namespace MathEconLibTest.Spatial.Gravity.FiniteTrade

/-! ## Two origins and three destinations -/

/-- Origin 0 cannot sell to destination 2, and origin 1 cannot sell to destination 1. -/
def closedRoutes : TradeKernel (Fin 2) (Fin 3) :=
  ⟨![![1, 1, 0], ![2, 0, 2]], fun i j => by fin_cases i <;> fin_cases j <;> norm_num,
    measurable_of_finite _⟩

/-- Destination 0 buys equally from both origins, destination 1 buys only from origin 0, and
destination 2 buys only from origin 1. -/
theorem two_origins_three_destinations :
    TradeEquations .count .count closedRoutes 1 ![1, 2] ![1 / 2, 1, 1] ![2, 4] ![2, 1, 3]
      ![![1, 1, 0], ![1, 0, 3]] := by
  refine (tradeEquations_iff_sums one_ne_zero (fun i => ?_) (fun j => ?_) (fun i => ?_)
    (fun j => ?_)).mpr ⟨fun j => ?_, ?_, fun i => ?_⟩
  · fin_cases i <;> norm_num
  · fin_cases j <;> norm_num
  · fin_cases i <;> norm_num
  · fin_cases j <;> norm_num
  · fin_cases j <;> norm_num [closedRoutes, DFunLike.coe, Real.rpow_neg_one, Fin.sum_univ_two]
  · funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sales, closedRoutes, DFunLike.coe, Real.rpow_neg_one]
  · fin_cases i <;> norm_num [Fin.sum_univ_three]

/-- The sales to each destination add up to its expenditure. -/
example (j : Fin 3) :
    ∑ i, (![![1, 1, 0], ![1, 0, 3]] : Fin 2 → Fin 3 → ℝ) i j = ![2, 1, 3] j := by
  rw [← integral_count]
  exact (two_origins_three_destinations.integral_sales_eq_expenditure j).2

/-- World income equals world expenditure. -/
example : ∑ i, (![2, 4] : Fin 2 → ℝ) i = ∑ j, (![2, 1, 3] : Fin 3 → ℝ) j := by
  rw [← integral_count, ← integral_count]
  exact (two_origins_three_destinations.total_income_eq_total_expenditure .of_finite).2

/-! ## Two cities with trade costs -/

/-- Delivering one unit from city 0 to city 1 takes 2 units at the origin, and from city 1 to
city 0 it takes 3. Domestic trade is costless. -/
def twoCityCosts : TradeCosts (Fin 2) (Fin 2) :=
  ⟨![![1, 2], ![3, 1]], fun i j => by fin_cases i <;> fin_cases j <;> norm_num,
    measurable_of_finite _⟩

/-- The two cities face different trade costs in each direction, and each spends 1/7 on goods from
the other. -/
theorem two_city_benchmark :
    TradeEquations .count .count (twoCityCosts.kernel 1) 1 ![1, 1] ![3 / 4, 2 / 3]
      ![4 / 7, 3 / 7] ![4 / 7, 3 / 7] ![![3 / 7, 1 / 7], ![1 / 7, 2 / 7]] := by
  refine (tradeEquations_iff_sums one_ne_zero (fun i => ?_) (fun j => ?_) (fun i => ?_)
    (fun j => ?_)).mpr ⟨fun j => ?_, ?_, fun i => ?_⟩
  · fin_cases i <;> norm_num
  · fin_cases j <;> norm_num
  · fin_cases i <;> norm_num
  · fin_cases j <;> norm_num
  · fin_cases j <;> norm_num [TradeCosts.kernel, twoCityCosts, DFunLike.coe, Real.rpow_neg_one,
      Fin.sum_univ_two]
  · funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sales, TradeCosts.kernel, twoCityCosts, DFunLike.coe, Real.rpow_neg_one]
  · fin_cases i <;> norm_num [Fin.sum_univ_two]

/-- Each city's purchases add up to its expenditure. -/
example (j : Fin 2) :
    ∑ i, (![![3 / 7, 1 / 7], ![1 / 7, 2 / 7]] : Fin 2 → Fin 2 → ℝ) i j = ![4 / 7, 3 / 7] j := by
  rw [← integral_count]
  exact (two_city_benchmark.integral_sales_eq_expenditure j).2

/-! ## Autarky -/

/-- Two cities that trade only with themselves. -/
def autarky : TradeKernel (Fin 2) (Fin 2) :=
  ⟨fun i j => if i = j then 1 else 0, fun i j => by split_ifs <;> norm_num, measurable_of_finite _⟩

/-- In autarky, take any positive incomes and let each city spend its income. Every pair of positive
producer prices then solves the trade equations, with each price index equal to the city's own
producer price, so relative prices are not determined. -/
theorem autarky_tradeEquations {ϕ : ℝ} (hϕ : ϕ ≠ 0) {p Y : Fin 2 → ℝ} (hp : ∀ i, 0 < p i)
    (hY : ∀ i, 0 < Y i) :
    TradeEquations .count .count autarky ϕ p p Y Y (fun i j => if i = j then Y i else 0) := by
  refine (tradeEquations_iff_sums hϕ hp hp hY hY).mpr ⟨fun j => ?_, ?_, fun i => ?_⟩
  · simp [autarky, DFunLike.coe]
  · funext i j
    by_cases h : i = j
    · subst h
      have := (Real.rpow_pos_of_pos (hp i) ϕ).ne'
      simp [sales, autarky, DFunLike.coe, Real.rpow_neg (hp i).le, this]
    · simp [sales, autarky, DFunLike.coe, h]
  · simp

end MathEconLibTest.Spatial.Gravity.FiniteTrade
