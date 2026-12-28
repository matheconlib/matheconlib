/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib

/-!
# Quota complements: public API pins and fleet counterexample

All three declarations are pinned through the root library import.
The three-plan fleet application was supplied by Arthur Ramos in the
[review of #1742](https://github.com/matheconlib/matheconlib/pull/1742#pullrequestreview-6531663125).
-/

@[expose] public section

open MathEconLib.ComparativeStatics

namespace MathEconLibTest.ComparativeStatics.Quota

/-! ## API pins -/

example : ∀ {X Q V : Type*} [Lattice Q] [AddCommMonoid V] [PartialOrder V]
    [IsOrderedCancelAddMonoid V] {d : X → Q}, (∀ x y, d x ≤ d y ∨ d y ≤ d x) →
      ∀ {profit : X → V} {v : Q → V},
        (∀ q, IsGreatest (profit '' {x | d x ≤ q}) (v q)) →
          ∀ s t, v s + v t ≤ v (s ⊔ t) + v (s ⊓ t) :=
  @Quota.supermodular_of_nested

example : ∀ {X V : Type*} [AddCommMonoid V] [PartialOrder V]
    [IsOrderedCancelAddMonoid V] {A B : Type*} [Lattice A] [Lattice B]
    {d : X → A × B}, (∀ x y, d x ≤ d y ∨ d y ≤ d x) →
      ∀ {profit : X → V} {v : A × B → V},
        (∀ q, IsGreatest (profit '' {x | d x ≤ q}) (v q)) →
          ∀ {a a' : A} {b b' : B}, a ≤ a' → b ≤ b' →
            v (a', b) + v (a, b') ≤ v (a', b') + v (a, b) :=
  @Quota.increasingDifferences_of_nested

example : ∀ {X Q : Type*} [Lattice Q] {d : X → Q} {idle : X},
    (∀ q, d idle ≤ q) →
      ((∀ (profit : X → ℕ) (v : Q → ℕ),
        (∀ q, IsGreatest (profit '' {x | d x ≤ q}) (v q)) →
          ∀ s t, v s + v t ≤ v (s ⊔ t) + v (s ⊓ t)) ↔
        ∀ x y, d x ≤ d y ∨ d y ≤ d x) :=
  @Quota.forall_supermodular_iff_nested

/-! ## Three-plan fleet (reviewer-supplied application) -/

/-- Idle, a target-only gear and a bycatch-only gear. -/
def requirement : Option Bool → ℕ × ℕ
  | none => (0, 0)
  | some true => (1, 0)
  | some false => (0, 1)

example : ¬ ∀ (profit : Option Bool → ℕ) (v : ℕ × ℕ → ℕ),
    (∀ q, IsGreatest (profit '' {x | requirement x ≤ q}) (v q)) →
      ∀ s t, v s + v t ≤ v (s ⊔ t) + v (s ⊓ t) := by
  rw [Quota.forall_supermodular_iff_nested (idle := none)
    (fun q ↦ by simp [requirement, Prod.le_def])]
  intro h
  simpa [requirement, Prod.le_def] using h (some true) (some false)

end MathEconLibTest.ComparativeStatics.Quota
