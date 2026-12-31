/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.Stochastic.Flow

/-! Public contracts for observed menus, their shared ranking law, and valid edges. -/

open MathEconLib.Probability MathEconLib.Choice.Stochastic
open Menus FullMenus RandomUtility

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

example (D : Set (Menu X)) (p : Rule D) :
    IsCommonMixture Ranking.choose p ↔
      ∃ d : FinDist (Ranking.Order X), ∀ A : D, p A = mixedRule D Ranking.choose d A := by
  simp only [IsCommonMixture, funext_iff]

example (p : FullRule X) :
    IsCommonMixture Ranking.choose p ↔
      ∀ x A, x ∈ A → 0 ≤ Falmagne.blockMarschak (probOfFinset p) x A :=
  fullMenu_iff_blockMarschak p

example (D : Set (Menu X)) (p : Rule D) (q : X → Finset X → ℝ) :
    Flow.Recovers q p ↔ ∀ (A : D) (x : ↥A.val.val),
      (p A).pmf x = ∑ B ∈ Finset.univ.filter (fun B : Finset X => A.val.val ⊆ B), q x B :=
  Flow.recovers_iff_upperSum q p

omit [Nonempty X] in
example {D : Set (Menu X)} {p : Rule D} {q : X → Finset X → ℝ}
    (hp : Flow.Recovers q p) (hq : ∀ x S, x ∈ S → 0 ≤ q x S) {A B : D}
    (hAB : A.val.val ⊆ B.val.val) (x : ↥A.val.val) :
    (p B).pmf ⟨x, hAB x.property⟩ ≤ (p A).pmf x :=
  hp.regularity hq hAB x

omit [Nonempty X] in
example {D : Set (Menu X)} {p : Rule D} (hp : IsCommonMixture Ranking.choose p) {A B : D}
    (hAB : A.val.val ⊆ B.val.val) (x : ↥A.val.val) :
    (p B).pmf ⟨x, hAB x.property⟩ ≤ (p A).pmf x :=
  Flow.regularity_of_commonMixture hp hAB x

example (p : FullRule X) (A : Finset X) (x : X) (hx : x ∉ A) :
    probOfFinset p A x = 0 := by simp [hx]

example (D : Set (Menu X)) (p : Rule D) :
    IsCommonMixture Ranking.choose p ↔
      ∃ z : Flow.Edge X → ℝ, Flow.IsEdgeUnitFlow z ∧
        Scores.vector p = FiniteMixture.Affine.observe Flow.incidence 0 z :=
  Flow.partialMenu_iff_edgeFlow D p

example (q : X → Finset X → ℝ) (source : (∑ x, q x Finset.univ) = 1)
    (conserve : ∀ A : Finset X, A.Nonempty → A ≠ Finset.univ →
      Falmagne.outflow q A = Falmagne.inflow q A) : Flow.SinkBalance q :=
  Flow.sink_of_source_conserve source conserve
