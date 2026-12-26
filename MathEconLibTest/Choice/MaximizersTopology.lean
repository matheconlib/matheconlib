/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib.Choice

/-!
# Topology of value-induced choice through the public import
-/

set_option linter.privateModule false

open MathEconLib.Choice MathEconLib.Choice.ChoiceFunction Set

example {A V : Type*} [TopologicalSpace A] [TopologicalSpace V] [Preorder V]
    [ClosedIciTopology V] {value : A → V} {S : Set A} (hS : IsCompact S)
    (hv : ContinuousOn value S) : IsCompact (ofValue value S) :=
  isCompact_maximizers_ofUtility hS hv

example {X A V : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace V]
    [Preorder V] [OrderClosedTopology V] {value : X × A → V} {S : Set A}
    (hS : IsClosed S) (hv : Continuous value) :
    IsClosed {p : X × A | p.2 ∈ ofValue (fun a ↦ value (p.1, a)) S} :=
  isClosed_graph_maximizers_ofUtility hS hv

-- Feasibility still excludes every candidate on an empty menu.
example {X A V : Type*} [Preorder V] (value : X × A → V) :
    {p : X × A | p.2 ∈ ofValue (fun a ↦ value (p.1, a)) ∅} = ∅ := by
  ext p
  simp

-- Every feasible candidate survives a tie, for every parameter.
example {X A V : Type*} [Preorder V] (value : X → V) (S : Set A) :
    {p : X × A | p.2 ∈ ofValue (fun _ ↦ value p.1) S} = univ ×ˢ S := by
  ext p
  simp [isMaxOn_iff]

#print axioms isCompact_maximizers_ofUtility
#print axioms isClosed_graph_maximizers_ofUtility
