/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Upper hemicontinuity from a closed graph and a common compact range

Let `F : X → Set Y` be a correspondence between topological spaces. If the graph of `F` is closed
in `X × Y` and every value `F x` lies in one fixed compact set `K`, then `F` is upper
hemicontinuous. Values may be empty, and neither space needs to be Hausdorff.

## Main statements

* `upperHemicontinuous_of_isClosed_graph_of_subset_compact`: a correspondence with a closed graph
  and values in a common compact set is upper hemicontinuous.

## Implementation notes

Upper hemicontinuity is equivalent to closedness of the lower inverse `{x | (F x ∩ C).Nonempty}`
of every closed `C ⊆ Y` (`upperHemicontinuous_iff_isClosed_compl_preimage_Iic_compl`). Pull the
graph back along `X × K → X × Y` and cut it down to points whose second coordinate lies in `C`.
This set is closed in `X × K`, and since `K` is compact the first projection `X × K → X` is a
closed map (`isClosedMap_fst_of_compactSpace`). Its image is the lower inverse of `C`, because
every value of `F` lies in `K`.

The converse direction, closedness of the graph of a compact-valued upper hemicontinuous map into
a Hausdorff space, is separate upstream work
([MathEconLib issue #187](https://github.com/matheconlib/matheconlib/issues/187),
[Mathlib PR #47164](https://github.com/leanprover-community/mathlib4/pull/47164)). The lemma here
asks for a closed graph and a common compact range instead.

## References

* Claude Berge, *Topological Spaces*, Oliver and Boyd, 1963, Chapter VI.
* Alexis Akira Toda, *Essential Mathematics for Economics*, CRC Press, 2025, Chapter 12.
  [DOI: 10.1201/9781032698953](https://doi.org/10.1201/9781032698953).
  [Chapter 12 slides on correspondences and the maximum theorem](https://raw.githubusercontent.com/alexisakira/EME/main/EME_slides.pdf#page=305).
-/

@[expose] public section

open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A correspondence whose graph is closed and whose values all lie in a fixed compact set is
upper hemicontinuous. Empty values are allowed. -/
theorem upperHemicontinuous_of_isClosed_graph_of_subset_compact {F : X → Set Y} {K : Set Y}
    (hK : IsCompact K) (hsub : ∀ x, F x ⊆ K)
    (hgraph : IsClosed {p : X × Y | p.2 ∈ F p.1}) :
    UpperHemicontinuous F := by
  rw [upperHemicontinuous_iff_isClosed_compl_preimage_Iic_compl]
  intro C hC
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hS : IsClosed {q : X × K | (q.2 : Y) ∈ F q.1 ∧ (q.2 : Y) ∈ C} :=
    (hgraph.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).inter
      (hC.preimage (continuous_subtype_val.comp continuous_snd))
  convert isClosedMap_fst_of_compactSpace _ hS using 1
  ext x
  constructor
  · intro hx
    obtain ⟨y, hyF, hyC⟩ := not_subset.mp hx
    exact ⟨(x, ⟨y, hsub x hyF⟩), ⟨hyF, not_not.mp hyC⟩, rfl⟩
  · rintro ⟨⟨x', y⟩, ⟨hyF, hyC⟩, rfl⟩ hx
    exact hx hyF hyC

end
