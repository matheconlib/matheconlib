/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.ForMathlib.Topology.Hemicontinuity

/-!
# Upper hemicontinuity from a closed graph: API checks

These checks pin the hypotheses of the closed-graph criterion. Neither space needs to be
Hausdorff, and empty values are allowed.
-/

namespace HemicontinuityCompatibility

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The criterion needs only a closed graph and one common compact range. -/
example {F : X → Set Y} {K : Set Y} (hK : IsCompact K) (hsub : ∀ x, F x ⊆ K)
    (hgraph : IsClosed {p : X × Y | p.2 ∈ F p.1}) : UpperHemicontinuous F :=
  upperHemicontinuous_of_isClosed_graph_of_subset_compact hK hsub hgraph

/-- The empty correspondence qualifies with `K = ∅`. -/
example : UpperHemicontinuous (fun _ : X => (∅ : Set Y)) :=
  upperHemicontinuous_of_isClosed_graph_of_subset_compact isCompact_empty
    (fun _ => subset_rfl) (by simp)

end HemicontinuityCompatibility
