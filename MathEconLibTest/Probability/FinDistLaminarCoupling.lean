/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Laminar and nested maximal couplings through the public import

These tests pin the native joint-law, report-level and finite hierarchy
statements without importing their implementation module directly.
-/

set_option linter.privateModule false

open MathEconLib.Probability Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

example (p q : FinDist α) (H : Finset (Finset α))
    (h : ∀ C ∈ H, ∀ D ∈ H, C ⊆ D ∨ D ⊆ C ∨ _root_.Disjoint C D) :
    ∃ J : FinDist (α × α), J.map Prod.fst = p ∧ J.map Prod.snd = q ∧
      ∀ C ∈ H, J.probEvent {z | z.1 ∈ C ∧ z.2 ∈ C} =
        min (p.probEvent {x | x ∈ C}) (q.probEvent {x | x ∈ C}) :=
  FinDist.exists_laminar_coupling p q H h

example {ι : Type*} {β : ι → Type*} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (p q : FinDist α) (H : Finset (Finset α))
    (h : ∀ C ∈ H, ∀ D ∈ H, C ⊆ D ∨ D ⊆ C ∨ _root_.Disjoint C D)
    (f : ∀ i, α → β i) (hf : ∀ i b, univ.filter (fun x => f i x = b) ∈ H) :
    ∃ J : FinDist (α × α), J.map Prod.fst = p ∧ J.map Prod.snd = q ∧
      ∀ i, J.probEvent {z | f i z.1 ≠ f i z.2} = (p.map (f i)).tv (q.map (f i)) :=
  FinDist.exists_laminar_maximal_reports p q H h f hf

example {ι : Type*} [Finite ι] [LinearOrder ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] (p q : FinDist α) (f : ∀ i, α → β i)
    (h : ∀ i j, i ≤ j → ∀ x y, f j x = f j y → f i x = f i y) :
    ∃ J : FinDist (α × α), J.map Prod.fst = p ∧ J.map Prod.snd = q ∧
      ∀ i, J.probEvent {z | f i z.1 ≠ f i z.2} = (p.map (f i)).tv (q.map (f i)) :=
  FinDist.exists_nested_maximal_reports p q f h
