/-
Copyright (c) 2026 tonerio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tonerio
-/
module

import MathEconLib.FairDivision

/-!
# API pins for indivisible-goods allocation

Compile-time checks of the public statements of `MathEconLib.FairDivision`, imported through the
umbrella module. A red check means a public statement changed.
-/

-- This module only contains `example`s, which are never public.
set_option linter.privateModule false

open MathEconLib MathEconLib.FairDivision MathEconLib.Preferences

namespace FairDivisionCompatibility

variable {I Good : Type*} [DecidableEq I] [DecidableEq Good] {G : Finset Good}
  {w : I → Good → ℝ}

example : Alloc G I = (↥G → I) := rfl

example (A : Alloc G I) (i : I) (g : Good) : g ∈ bundle A i ↔ ∃ h : g ∈ G, A ⟨g, h⟩ = i :=
  mem_bundle

example (A : Alloc G I) [Fintype I] : Finset.univ.biUnion (bundle A) = G :=
  biUnion_bundle A

example (A : Alloc G I) {i j : I} (hij : i ≠ j) : Disjoint (bundle A i) (bundle A j) :=
  disjoint_bundle A hij

example (i : I) (B : Finset Good) : bundleValue w i B = ∑ g ∈ B, w i g := rfl

example : NonnegOn G w ↔ ∀ i, ∀ g ∈ G, 0 ≤ w i g := Iff.rfl

example (A : Alloc G I) :
    IsEF G w A ↔ ∀ i j, bundleValue w i (bundle A j) ≤ bundleValue w i (bundle A i) := isEF_iff

/-- The additive predicates specialize envy under preferences over bundles. -/
example (A : Alloc G I) : IsEF G w A ↔ IsEnvyFreeWith (additivePreference w) A := Iff.rfl

example (A : Alloc G I) : IsEF1 G w A ↔ IsEF1With (additivePreference w) A := Iff.rfl

example (R : I → Preference (Finset Good)) (A : Alloc G I) :
    IsEF1With R A ↔ ∀ i j, (bundle A j).Nonempty →
      ∃ g ∈ bundle A j, (R i).le ((bundle A j).erase g) (bundle A i) := Iff.rfl

example (i : I) : additivePreference w i = Preference.ofUtility (bundleValue w i) := rfl

example (A : Alloc G I) :
    IsEF1 G w A ↔ ∀ i j, (bundle A j).Nonempty →
      ∃ g ∈ bundle A j,
        bundleValue w i ((bundle A j).erase g) ≤ bundleValue w i (bundle A i) := isEF1_iff

example {turn : Fin G.card → I} (τ : GreedyTrace G w turn) (s : Fin G.card) :
    (τ.pick s : Good) ∈
      Choice.maximizers (Preference.ofUtility (w (turn s))) (τ.remaining s) :=
  τ.pick_mem_maximizers s

example (turn : Fin G.card → I) : Nonempty (GreedyTrace G w turn) :=
  nonempty_greedyTrace G w turn

example {n : ℕ} (e : Fin n ≃ I) (hn : 0 < n) (hw : NonnegOn G w)
    (τ : GreedyTrace G w (roundRobinTurn e hn)) : IsEF1 G w τ.alloc :=
  τ.isEF1 hw

example {n : ℕ} (e : Fin n ≃ I) (hn : 0 < n) (τ : GreedyTrace G w (roundRobinTurn e hn))
    (i j : I) : (bundle τ.alloc j).card ≤ (bundle τ.alloc i).card + 1 :=
  τ.card_bundle_le_add_one i j

example {m : ℕ} (turn : Fin m → I) :
    IsPrefixBalanced turn ↔ ∀ (t : Fin m) (i j : I),
      (Finset.univ.filter (fun s ↦ s ≤ t ∧ turn s = j)).card ≤
        (Finset.univ.filter (fun s ↦ s ≤ t ∧ turn s = i)).card + 1 := Iff.rfl

example {m : ℕ} {turn : Fin m → I} (h : IsPrefixBalanced turn) (i j : I)
    (hne : ∃ t, turn t = j) :
    ∃ t₀ : Fin m, turn t₀ = j ∧ ∃ f : Fin m → Fin m,
      (∀ t, turn t = j → t ≠ t₀ → turn (f t) = i ∧ f t ≤ t) ∧
      Set.InjOn f {t | turn t = j ∧ t ≠ t₀} :=
  h.exists_injOn_turn_le i j hne

example {turn : Fin G.card → I} (τ : GreedyTrace G w turn) (hw : NonnegOn G w)
    (hturn : IsPrefixBalanced turn) : IsEF1 G w τ.alloc :=
  τ.isEF1_of_isPrefixBalanced hw hturn

example {n m : ℕ} (e : Fin n ≃ I) (hn : 0 < n) :
    IsPrefixBalanced (roundRobinTurn (m := m) e hn) :=
  roundRobinTurn_isPrefixBalanced e hn

example [Finite I] [Nonempty I] (hw : NonnegOn G w) : ∃ A : Alloc G I, IsEF1 G w A :=
  exists_isEF1 hw

/-- The statement in the form requested for finite nonempty agent types. -/
example [Fintype I] [Nonempty I] (hw : NonnegOn G w) : ∃ A : Alloc G I, IsEF1 G w A :=
  exists_isEF1 hw

end FairDivisionCompatibility
