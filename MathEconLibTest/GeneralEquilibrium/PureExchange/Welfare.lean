/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.GeneralEquilibrium.PureExchange

/-! Public-import contracts and the empty-household boundary for #441. -/

set_option linter.privateModule false

open MathEconLib.Preferences MathEconLib.RevealedPreference MathEconLib.Welfare
open MathEconLib.GeneralEquilibrium.PureExchange

example {L : ℕ} {I : Type*} [Fintype I] [Nonempty I]
    (e : I → Bundle L) (P : I → CompletePreference (Orthant L))
    (p : Bundle L) (x : I → Orthant L) (h : IsWalrasianEquilibrium e P p x) :
    IsWeaklyParetoEfficient (allocationPreferences P) (feasibleAllocations e) x :=
  h.isWeaklyParetoEfficient

example {L : ℕ} {I : Type*} [Fintype I]
    (e : I → Bundle L) (P : I → CompletePreference (Orthant L))
    (p : Bundle L) (x : I → Orthant L) (h : IsWalrasianEquilibrium e P p x)
    (hP : ∀ i, IsLocallyNonsatiated (P i)) :
    IsParetoEfficient (allocationPreferences P) (feasibleAllocations e) x :=
  h.isParetoEfficient hP

example (e : Fin 0 → Bundle 2) (P : Fin 0 → CompletePreference (Orthant 2)) :
    ∃ (p : Bundle 2) (x : Fin 0 → Orthant 2),
      IsWalrasianEquilibrium e P p x ∧ (∀ k, 0 < p k) ∧
      IsParetoEfficient (allocationPreferences P) (feasibleAllocations e) x ∧
      ¬ IsWeaklyParetoEfficient (allocationPreferences P) (feasibleAllocations e) x := by
  obtain ⟨p, x, h, _, hp, _⟩ :=
    exists_walrasianEquilibrium (by decide) e P (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i)
  exact ⟨p, x, h, hp, h.isParetoEfficient (fun i => Fin.elim0 i),
    not_isWeaklyParetoEfficient_of_isEmpty _ _ _⟩
