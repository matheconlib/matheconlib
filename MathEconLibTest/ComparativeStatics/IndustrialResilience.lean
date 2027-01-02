/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/

import MathEconLib.ComparativeStatics.IndustrialResilience

/-!
# Protecting an essential customer in a three-firm chain

Firm 0 is hit directly. Losing it disables firm 1, whose loss disables firm 2.
The sponsor only needs firm 2 to keep operating.
-/

open MathEconLib.ComparativeStatics IndustrialResilience ThresholdCascade

private def supply (i j : Fin 3) : ℕ := if i.val = j.val + 1 then 1 else 0

private def cascade := threshold supply (fun _ => 1)

private def fee (p : ℕ) (i : Fin 3) : ℕ := if i = 0 then 5 else if i = 1 then p else 7

example : failures cascade {0} ∅ = Finset.univ := by decide

example : failures cascade {0} {1} = {0} := by decide

example : failures cascade {0} {2} = {0, 1} := by decide

example : minimumProtection cascade {0} {2} (fee 2) = 2 := by decide

example : optimalBoundaries cascade {0} {2} (fee 2) = {{1}} := by decide

example : optimalBoundaries cascade {0} {2} (fee 5) = {{0}, {1}} := by decide

example : optimalBoundaries cascade {0} {2} (fee 6) = {{0}} := by decide

example : minimumProtection cascade ∅ {2} (fee 2) = 0 := by decide

example : minimumProtection cascade {0} Finset.univ (fee 2) = 5 := by decide

example : ¬ ∃ s, Disjoint {2} (failures cascade {0} s) ∧ ∑ i ∈ s, fee 2 i ≤ 1 := by
  rw [← budget_iff cascade {0} {2} (fee 2)
    (threshold_mono supply _ (fun _ _ => Nat.zero_le _)) (fun _ => Nat.zero_le _)]
  decide

section
variable {ι R : Type*} [DecidableEq ι] [Fintype ι] [AddCommMonoid R] [LinearOrder R]
  [AddLeftMono R] (e : Finset ι → Finset ι) (a b k s d : Finset ι) (p : ι → R) (hm : Monotone e)

example (hs : Disjoint k (failures e a s)) (hc : b \ a ⊆ d) :
    Disjoint k (failures e b (s ∪ d)) :=
  safe_union_of_sdiff_subset e a k hm hs hc

example (hp : ∀ i, 0 ≤ p i) :
    minimumProtection e b k p ≤ minimumProtection e a k p + ∑ i ∈ b \ a, p i :=
  minimumProtection_le_add_new e a k p b hm hp
end

-- With no spillovers the only essential firm costs seven to protect. The bound is tight.
private def inert (_ : Finset (Fin 1)) : Finset (Fin 1) := ∅

example : minimumProtection inert {0} {0} (fun _ => (7 : ℕ)) =
    minimumProtection inert ∅ {0} (fun _ => (7 : ℕ)) + 7 := by decide

-- Swapping direct losses can increase the bill even when the shock size is unchanged.
example : minimumProtection cascade {2} {2} (fee 2) = 7 := by decide
