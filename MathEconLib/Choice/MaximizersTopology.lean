/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.OrderClosed

/-!
# Topology of value-induced choice on a fixed menu

Closed upper contours give compact sets of maximizers on compact menus. A jointly continuous value
and a closed value order give a closed graph as the parameter varies over a fixed closed menu.
-/

public section

namespace MathEconLib.Choice

open Preferences Set Topology

variable {A V : Type*} [TopologicalSpace A] [TopologicalSpace V] [Preorder V]

/-- The maximizers of a continuous value on a compact menu form a compact set. -/
theorem isCompact_maximizers_ofUtility [ClosedIciTopology V]
    {value : A → V} {S : Set A} (hS : IsCompact S) (hv : ContinuousOn value S) :
    IsCompact (maximizers (Preference.ofUtility value) S) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hsub : IsEmbedding (Subtype.val : S → A) := IsEmbedding.subtypeVal
  refine (hsub.isInducing.isCompact_preimage_iff ?_).mp ?_
  · rw [Subtype.range_coe_subtype]
    exact maximizers_subset _ S
  apply IsClosed.isCompact
  simpa only [Set.preimage, mem_maximizers_ofUtility, Subtype.coe_prop, true_and,
    isMaxOn_iff, ofPred_forall, Set.mem_Ici, Set.domRestrict_apply]
    using isClosed_biInter (s := S) fun a _ ↦
      (isClosed_Ici (a := value a)).preimage (continuousOn_iff_continuous_domRestrict.mp hv)

/-- Maximizers on a fixed closed menu have a closed graph for a jointly continuous value. -/
theorem isClosed_graph_maximizers_ofUtility {X : Type*} [TopologicalSpace X] [OrderClosedTopology V]
    {value : X × A → V} {S : Set A} (hS : IsClosed S) (hv : Continuous value) :
    IsClosed {p : X × A | p.2 ∈ maximizers (Preference.ofUtility fun a ↦ value (p.1, a)) S} := by
  simp only [mem_maximizers_ofUtility, isMaxOn_iff, ofPred_and, ofPred_forall]
  exact (hS.preimage continuous_snd).inter (isClosed_biInter fun a _ ↦
    isClosed_le (hv.comp (continuous_fst.prodMk continuous_const)) hv)

end MathEconLib.Choice
