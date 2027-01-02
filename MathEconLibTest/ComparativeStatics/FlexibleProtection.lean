/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/

import MathEconLib.ComparativeStatics.FlexibleProtection

/-!
# Breaking a tie between suppliers

The essential customer 3 fails when any two suppliers fail. Initially only
the joint loss of 0 and 1 is possible. Either supplier costs two to protect.
A revised forecast adds a possible joint loss with supplier 2.
-/

open MathEconLib.ComparativeStatics.IndustrialResilience
open MathEconLib.ComparativeStatics.ThresholdCascade

private def input (i j : Fin 4) : ℕ := if i = 3 ∧ j ≠ 3 then 1 else 0
private def exposure := threshold input (fun _ => 2)
private def fee (i : Fin 4) : ℕ := if i < 2 then 2 else 5
private def today : Finset (Finset (Fin 4)) := {{0, 1}}
private def left : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}}
private def right : Finset (Finset (Fin 4)) := {{0, 1}, {1, 2}}
private def oneSide : Finset (Finset (Finset (Fin 4))) := {today, left}
private def both : Finset (Finset (Finset (Fin 4))) := {left, right}
private theorem ho : oneSide.Nonempty := by decide
private theorem hb : both.Nonempty := by decide

example : optimalShields exposure today {3} fee = {{0}, {1}} := by decide

-- Only one initial optimum avoids any future bill in the asymmetric menu.
example : flexiblePlans exposure today {3} fee ho = {{0}} := by decide
example : flexibleCost exposure today {3} fee ho = 0 := by decide

-- For opposite revisions no fixed initial choice achieves the informed budget.
example : flexiblePlans exposure today {3} fee hb = {{0}, {1}} := by decide
example : informedCost exposure today {3} fee hb = 0 := by decide
example : flexibleCost exposure today {3} fee hb = 2 := by decide
example : flexibleCost exposure today {3} fee hb =
    robustCost exposure today {3} fee + informedCost exposure today {3} fee hb := by decide

example : flexibleCost exposure today {3} fee ho = informedCost exposure today {3} fee ho := by
  apply flexibleCost_eq_informedCost_of_dominant exposure today {3} fee ho
    (threshold_mono input _ (fun _ _ => Nat.zero_le _)) (stress := left)
  · decide
  · decide

example : flexibleCost exposure today {3} fee hb ≤
    robustCost exposure today {3} fee + informedCost exposure today {3} fee hb :=
  flexibleCost_le_add_informedCost exposure today {3} fee hb
    (threshold_mono input _ (fun _ _ => Nat.zero_le _)) (fun _ => Nat.zero_le _)
