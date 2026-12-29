/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.RevealedPreference.WGARP.ObservationCount

/-!
# Eight observations cannot implement all patterns with three forbidden incomes
-/

set_option linter.privateModule false

open MathEconLib.RevealedPreference

#print axioms MathEconLib.RevealedPreference.three_le_card_of_full_empty
#print axioms MathEconLib.RevealedPreference.isLeast_wgarp_observation_count

example (p : Bundle 4) (hp : ∀ i, 0 < p i) :
    ¬ (∀ S B : Finset ℝ, (∀ w ∈ S, 0 < w) → B ⊆ S → B.card = 3 →
      ∃ (I : Type) (_ : Fintype I) (D : Dataset 4 I), Fintype.card I ≤ 8 ∧ WGARP D ∧
        ∀ w ∈ S, ∀ (x : Bundle 4) (hx : Nonnegative x), dot p x = w →
          (WGARP (D.withPurchase p hp x hx) ↔ w ∉ B)) := by
  intro h
  have bad : 3 * 3 ≤ (8 : ℕ) :=
    (isLeast_wgarp_observation_count (by decide : 3 ≤ 4) p hp 3).2 h
  omega
