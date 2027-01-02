/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/

import MathEconLib.ComparativeStatics.ThresholdCascade

/-!
# Directed adoption and boundary tests

Each merchant after the first breaks even exactly when its predecessor joins.
Reversing the seed changes coverage. The forward rollout needs both available rounds.
-/

open MathEconLib.ComparativeStatics.ThresholdCascade

private def chain (i j : Fin 3) : ℕ := if i.val = j.val + 1 then 1 else 0

example : outcome (threshold chain (fun _ => 1)) {0} = Finset.univ := by decide

example : outcome (threshold chain (fun _ => 1)) {2} = {2} := by decide

example : users (threshold chain (fun _ => 1)) {0} 1 = {0, 1} := by decide

example : outcome (threshold chain (fun _ => 0)) ∅ = Finset.univ := by decide

example : Resistant (threshold chain (fun _ => 1)) {0, 1} := by
  rw [resistant_threshold_iff]
  decide

example (seed : Finset (Fin 3)) :
    outcome (threshold chain (fun _ => 1)) seed = Finset.univ ↔
      ∀ g : Finset (Fin 3), g.Nonempty → Disjoint seed g →
        ∃ i ∈ g, 1 ≤ ∑ j ∈ gᶜ, chain i j :=
  full_adoption_iff chain _ (fun _ _ => Nat.zero_le _) seed
