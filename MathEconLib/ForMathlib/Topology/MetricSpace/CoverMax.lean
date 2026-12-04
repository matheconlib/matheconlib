/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Cover

import Mathlib.Data.Finset.Max
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Maximizing over a cover

Let `G ⊆ S` be a `δ`-cover of `S`, and let `f` be `L`-Lipschitz on `S`. Then a maximizer of `f`
over `G` comes within `L * δ` of every value of `f` on `S`. Every point of `S` has a point of
`G` within distance `δ`, the Lipschitz bound moves the value by at most `L * δ`, and the maximizer
over `G` is at least as good as that point.

The grid need not be finite and the maximum over `S` need not be attained. Finiteness and
nonemptiness are used only to produce a maximizer over `G`.

## Main statements

* `Metric.IsCover.le_add_mul_of_isMaxOn`: a maximizer over the cover is within `L * δ` of every
  value on `S`.
* `Metric.IsCover.sub_le_mul_of_isMaxOn`: the loss relative to a maximizer over `S` is at most
  `L * δ`.
* `Metric.IsCover.exists_isMaxOn_le_add_mul`: a finite nonempty cover has a maximizer satisfying
  the bound.
-/

@[expose] public section

open scoped NNReal

namespace Metric

variable {X : Type*} [PseudoMetricSpace X] {δ L : ℝ≥0} {S G : Set X} {f : X → ℝ}

/-- A maximizer of an `L`-Lipschitz function over a `δ`-cover `G ⊆ S` of `S` is within `L * δ`
of every value on `S`. The grid maximizer itself need not be compared with a maximizer over `S`,
which may not exist. -/
theorem IsCover.le_add_mul_of_isMaxOn (hG : IsCover δ S G) (hGS : G ⊆ S)
    (hf : LipschitzOnWith L f S) {g : X} (hg : IsMaxOn f G g) {p : X} (hp : p ∈ S) :
    f p ≤ f g + L * δ := by
  obtain ⟨q, hq, hpq⟩ : ∃ q ∈ G, dist p q ≤ δ := by
    simpa using hG.subset_iUnion_closedBall hp
  calc
    f p ≤ f q + L * dist p q := hf.le_add_mul hp (hGS hq)
    _ ≤ f g + L * δ := add_le_add (hg hq) (mul_le_mul_of_nonneg_left hpq L.coe_nonneg)

/-- Relative to a maximizer `p` of `f` over `S`, a feasible maximizer over a `δ`-cover loses
between `0` and `L * δ`. -/
theorem IsCover.sub_le_mul_of_isMaxOn (hG : IsCover δ S G) (hGS : G ⊆ S)
    (hf : LipschitzOnWith L f S) {g : X} (hg : IsMaxOn f G g) (hgG : g ∈ G) {p : X}
    (hp : p ∈ S) (hpS : IsMaxOn f S p) :
    0 ≤ f p - f g ∧ f p - f g ≤ L * δ :=
  ⟨sub_nonneg.mpr (hpS (hGS hgG)),
    sub_le_iff_le_add'.mpr (hG.le_add_mul_of_isMaxOn hGS hf hg hp)⟩

/-- A finite nonempty `δ`-cover `G ⊆ S` of `S` has a maximizer of `f`, and it is within `L * δ`
of every value on `S`. -/
theorem IsCover.exists_isMaxOn_le_add_mul (hG : IsCover δ S G) (hGS : G ⊆ S)
    (hfin : G.Finite) (hne : G.Nonempty) (hf : LipschitzOnWith L f S) :
    ∃ g ∈ G, IsMaxOn f G g ∧ ∀ p ∈ S, f p ≤ f g + L * δ := by
  obtain ⟨g, hgG, hgmax⟩ := hfin.toFinset.exists_max_image f (by simpa using hne)
  have hg : IsMaxOn f G g := fun q hq ↦ hgmax q (by simpa using hq)
  exact ⟨g, by simpa using hgG, hg, fun p hp ↦ hG.le_add_mul_of_isMaxOn hGS hf hg hp⟩

end Metric
