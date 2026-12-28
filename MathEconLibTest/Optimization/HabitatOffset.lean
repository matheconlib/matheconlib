/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib

/-!
# HabitatOffset public API and application
-/

public section

open MathEconLib.Optimization.HabitatOffset

namespace MathEconLibTest.Optimization.HabitatOffset

variable {ι : Type*} [Fintype ι] {g c x : ι → ℝ} {p t : ℝ}

example :
    (∑ i, c i * x i) - p * t =
      p * ((∑ i, g i * x i) - t) + ∑ i, (c i - p * g i) * x i :=
  excess_eq g c x p t

example (hp : 0 ≤ p) (hc : ∀ i, p * g i ≤ c i)
    (hx : ∀ i, 0 ≤ x i) (ht : t ≤ ∑ i, g i * x i) :
    p * t ≤ ∑ i, c i * x i :=
  cost_lower_bound hp hc hx ht

example (hp : 0 ≤ p) (hc : ∀ i, p * g i ≤ c i)
    (hx : ∀ i, 0 ≤ x i) (ht : t ≤ ∑ i, g i * x i) :
    (∑ i, c i * x i) = p * t ↔
      p * ((∑ i, g i * x i) - t) = 0 ∧ ∀ i, 0 < x i → c i = p * g i :=
  cost_eq_iff hp hc hx ht

private def gain (i : Bool) : ℝ := if i then 4 else 1
private def cost (i : Bool) : ℝ := if i then 8 else 3

/- Restoring the more expensive site costs only two per verified unit. -/
example : IsLeast ((fun x : Bool → ℝ ↦ ∑ i, cost i * x i) ''
    {x | (∀ i, 0 ≤ x i) ∧ 10 ≤ ∑ i, gain i * x i}) 20 := by
  rw [show (20 : ℝ) = 2 * 10 by norm_num]
  apply least_cost (j := true)
  · norm_num
  · intro i
    cases i <;> norm_num [cost, gain]
  · norm_num [gain]
  · norm_num [cost, gain]
  · norm_num

end MathEconLibTest.Optimization.HabitatOffset
