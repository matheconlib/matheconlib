/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.RevealedPreference.WGARP.TwoGoods

/-!
# The missing middle cannot occur with two goods
-/

set_option linter.privateModule false

open MathEconLib.RevealedPreference

#print axioms MathEconLib.RevealedPreference.exists_wgarp_withUnitPurchase_one
#print axioms MathEconLib.RevealedPreference.exists_wgarp_withUnitPurchase_two
#print axioms MathEconLib.RevealedPreference.isLeast_wgarp_income_pattern

example {T : Type} [Finite T] (D : Dataset 2 T) (hD : WGARP D) :
    ¬ (∀ (x : Bundle 2) (hx : Nonnegative x), ∑ i, x i = 2 →
      ¬ WGARP (D.withUnitPurchase x hx)) := by
  obtain ⟨x, hx, e, ok⟩ := exists_wgarp_withUnitPurchase_two D hD 2 (by norm_num)
  exact fun empty => empty x hx e ok
