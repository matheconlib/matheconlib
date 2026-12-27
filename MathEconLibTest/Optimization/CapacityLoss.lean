/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.CapacityLoss

/-!
# Pumping capacity under an outage

Both portfolios supply 13 units normally. Concentration changes the guaranteed
capacity after one pump fails from 8 to 5.
-/

namespace MathEconLibTest.CapacityLoss

open MathEconLib.Optimization.CapacityLoss

/-- Pump capacities 8, 3 and 2. -/
public def concentrated (j : Fin 3) : ℤ := if j = 0 then 8 else if j = 1 then 3 else 2

/-- Pump capacities 5, 4 and 4. -/
public def balanced (j : Fin 3) : ℤ := if j = 0 then 5 else 4

example : (∑ j, concentrated j) = 13 ∧ (∑ j, balanced j) = 13 := by decide

example (d : ℤ) :
    (∀ f : Finset (Fin 3), f.card ≤ 1 → d ≤ ∑ j ∈ Finset.univ \ f, concentrated j) ↔
      d ≤ 5 := by
  rw [survives_iff_largest concentrated Finset.univ 1 (by decide) (l := {0})
    (by unfold Largest; decide)]
  rw [show (∑ j ∈ Finset.univ \ {0}, concentrated j) = 5 by decide]

example (d : ℤ) :
    (∀ f : Finset (Fin 3), f.card ≤ 1 → d ≤ ∑ j ∈ Finset.univ \ f, balanced j) ↔
      d ≤ 8 := by
  rw [survives_iff_largest balanced Finset.univ 1 (by decide) (l := {0})
    (by unfold Largest; decide)]
  rw [show (∑ j ∈ Finset.univ \ {0}, balanced j) = 8 by decide]

example : capped concentrated Finset.univ 1 3 = 5 ∧ capped balanced Finset.univ 1 4 = 8 := by
  decide

-- Either of the two tied smaller pumps can be removed second.
example : Largest balanced Finset.univ 2 {0, 1} ∧ Largest balanced Finset.univ 2 {0, 2} := by
  unfold Largest
  decide

example : Largest balanced Finset.univ 0 ∅ ∧ Largest balanced Finset.univ 5 Finset.univ := by
  unfold Largest
  decide

-- Negative contributions invalidate compulsory removal. Keeping a negative
-- contributor can leave less capacity than losing it.
example : (∑ _j ∈ (Finset.univ : Finset Unit), (-1 : ℤ)) <
    ∑ _j ∈ (Finset.univ : Finset Unit) \ Finset.univ, (-1 : ℤ) := by decide

end MathEconLibTest.CapacityLoss
