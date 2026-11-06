/-
Copyright (c) 2026 Daniel Lyng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng
-/
import Init

/-!
# Implicit arguments

These declarations exercise implicit arguments that only a named argument identifies.
-/

namespace DocsFixture

structure Game (A : Type) where
  payoff : A → Nat

def Game.IsDominant {A : Type} {G : Game A} (a : A) : Prop :=
  ∀ b, G.payoff b ≤ G.payoff a

def Game.const (A : Type) (n : Nat) : Game A := ⟨fun _ => n⟩

theorem Game.payoff_le {A : Type} {G : Game A} {a : A} (ha : Game.IsDominant (G := G) a)
    (b : A) : G.payoff b ≤ G.payoff a := ha b

theorem Game.isDominant_const {A : Type} (n : Nat) (a : A) :
    Game.IsDominant (G := Game.const A n) a := fun _ => Nat.le_refl n

structure DominantAction {A : Type} (G : Game A) where
  action : A
  dominant : Game.IsDominant (G := G) action

theorem Game.id_eq {A : Type} (G : Game A) : id G = G := rfl

end DocsFixture
