/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib.Optimization.ResourceExpansion

/-!
# Joint expansion versus direct purchases

A unit of joint investment costs three and delivers one unit of each resource.
Direct purchases cost two per unit. At targets one and two, invest one and
buy one unit of the second resource. Both single-channel alternatives cost
six while the combined plan costs five. The supporting prices are one and two.
-/

open MathEconLib.Optimization.ResourceExpansion

namespace MathEconLibTest.ResourceExpansion

private def goals (i : Bool) : ℝ := if i then 2 else 1
private def price (i : Bool) : ℝ := if i then 2 else 1

private theorem witness : Certificate (Set.Ici (0 : ℝ)) (fun y ↦ 3 * y) (fun _ y ↦ y)
    (fun _ ↦ 2) goals 1 price := by
  constructor
  · norm_num
  · constructor <;> intro i <;> cases i <;> norm_num [price]
  · intro i
    cases i <;> norm_num [goals, price, purchase]
  · intro y _
    norm_num [Fintype.sum_bool, goals, price]
    linarith

example (y : ℝ) (hy : 0 ≤ y) (z : Bool → ℝ) (hz : ∀ i, 0 ≤ z i)
    (h : ∀ i, goals i ≤ y + z i) : 5 ≤ 3 * y + 2 * z true + 2 * z false := by
  have hh := least_cost witness y hy z hz h
  norm_num [purchase, goals, Fintype.sum_bool] at hh
  linarith

example (r z : Bool → ℝ) (y : ℝ) (hy : 0 ≤ y) (hz : ∀ i, 0 ≤ z i)
    (h : ∀ i, r i ≤ y + z i) : r false + 2 * r true ≤ 3 * y + 2 * z true + 2 * z false := by
  have hh := support witness r z y hy hz h
  norm_num [purchase, goals, price, Fintype.sum_bool] at hh
  linarith

end MathEconLibTest.ResourceExpansion
