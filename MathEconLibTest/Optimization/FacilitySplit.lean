/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.FacilitySplit
import Mathlib.Tactic.NormNum

/-!
# Investment in separate pumping sites

Two unchanged pumps supply 3 and 2. Replace the 8-unit site by two 4-unit sites.
Demand is 7, the value per unit is 6, the discounted period weight is 3, and the
new plan costs 2 more per period to operate. Construction can cost 30 more.
-/

namespace MathEconLibTest.FacilitySplit

open MathEconLib.Optimization.FacilitySplit MathEconLib.Optimization.CapacityLoss

/-- Sites 3 and 4 replace site 2. Site 5 is another large pump for the tie test. -/
public def pump (j : Fin 6) : ℤ :=
  if j = 0 then 3 else if j = 1 then 2 else if j = 2 ∨ j = 5 then 8 else 4

private theorem hp : ∀ j, 0 ≤ pump j := by decide

private theorem old_output : firm pump {2, 0, 1} 1 = 5 := by
  rw [firm_eq _ _ _ hp (l := {2}) (by unfold Largest; decide)]
  decide

private theorem new_output : firm pump {3, 4, 0, 1} 1 = 9 := by
  rw [firm_eq _ _ _ hp (l := {3}) (by unfold Largest; decide)]
  decide

example (extra : ℤ) :
    net 7 6 3 (firm pump {2, 0, 1} 1) 1 100 ≤
      net 7 6 3 (firm pump {3, 4, 0, 1} 1) 3 (100 + extra) ↔ extra ≤ 30 := by
  rw [split_pays_iff pump {0, 1} 0 hp (i := 2) (x := 3) (y := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide),
    ← split_gain pump {0, 1} 0 hp (i := 2) (x := 3) (y := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide), old_output, new_output]
  norm_num [premium]

example : net (7 : ℤ) 6 3 5 1 100 = net 7 6 3 9 3 130 ∧
    net (7 : ℤ) 6 3 9 3 131 < net 7 6 3 5 1 100 := by decide

-- With two losses, both replacements can fail, leaving only the unchanged sites.
example : firm pump {3, 4, 0, 1} 2 = 5 := by
  rw [firm_eq _ _ _ hp (l := {3, 4})
    (by unfold Largest; decide)]
  decide

-- If a single shared outage disables both replacements, only 5 units survive.
example : (∑ j ∈ ({3, 4, 0, 1} : Finset (Fin 6)) \ {3, 4}, pump j) = 5 ∧ 5 <
    firm pump {3, 4, 0, 1} 1 := by
  rw [new_output]
  decide

-- A tie for the largest site makes the same split worthless under one failure.
example : firm pump {2, 5} 1 = firm pump {3, 4, 5} 1 := by
  rw [firm_eq _ _ _ hp (l := {2}) (by unfold Largest; decide),
    firm_eq _ _ _ hp (l := {5}) (by unfold Largest; decide)]
  decide

end MathEconLibTest.FacilitySplit
