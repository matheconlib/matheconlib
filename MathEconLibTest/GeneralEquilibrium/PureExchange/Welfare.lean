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

open scoped BigOperators

-- Pin the economics of the definitions, not just the names of the wrappers.
example {L : ℕ} {I : Type*} [Fintype I]
    (e : I → Bundle L) (y : I → Orthant L) :
    y ∈ feasibleAllocations e ↔ (∑ i, (y i).val) ≤ ∑ i, e i :=
  Iff.rfl

example {L : ℕ} {I : Type*}
    (P : I → CompletePreference (Orthant L)) (i : I) (x y : I → Orthant L) :
    (allocationPreferences P i).le x y ↔ (P i).le (x i) (y i) :=
  Iff.rfl

example {L : ℕ} (P : CompletePreference (Orthant L)) :
    IsLocallyNonsatiated P ↔
      ∀ x (U : Set (Orthant L)), IsOpen U → x ∈ U →
        ∃ y ∈ U, P.le x y ∧ ¬ P.le y x :=
  Iff.rfl

-- Free disposal allows strict resource slack, even with a nonempty household type.
example :
    (fun _ : Fin 1 => (⟨0, le_rfl⟩ : Orthant 1)) ∈
      feasibleAllocations (fun _ : Fin 1 => (1 : Bundle 1)) := by
  change (∑ _ : Fin 1, (0 : Bundle 1)) ≤ ∑ _ : Fin 1, (1 : Bundle 1)
  intro k
  simp [Finset.sum_apply]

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
