/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.ForMathlib.Topology.Hemicontinuity

/-!
# Upper hemicontinuity from a closed graph: API checks

The public import supports empty values with an empty compact range.
-/

namespace HemicontinuityCompatibility

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The empty correspondence qualifies with `K = ∅`. -/
example : UpperHemicontinuous (fun _ : X => (∅ : Set Y)) :=
  upperHemicontinuous_of_isClosed_graph_of_subset_compact isCompact_empty
    (fun _ => subset_rfl) (by simp)

end HemicontinuityCompatibility
