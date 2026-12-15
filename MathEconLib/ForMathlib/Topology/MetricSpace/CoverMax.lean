/-
Copyright (c) 2026 Arthur Freitas Ramos, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, Bo Cowgill
-/
module

public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Cover

import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Maximizing over a cover

Let `G ⊆ S` be a `δ`-cover of `S`, and let `f` be `L`-Lipschitz on `S`. If `g` maximizes `f`
over `G`, then every value of `f` on `S` is at most `f g + L * δ`. The bound is one-sided: since
`g ∈ G ⊆ S`, values on `S` may also lie below `f g`. Every point of `S` has a point of `G` within
distance `δ`, the Lipschitz bound moves the value by at most `L * δ`, and the maximizer over `G`
is at least as good as that point.

The grid need not be finite and the maximum over `S` need not be attained. Finiteness and
nonemptiness are used only to produce a maximizer over `G`.

## Main statements

* `Metric.IsCover.le_add_mul_of_isMaxOn`: if `g` maximizes `f` over the cover, every value on `S`
  is at most `f g + L * δ`.
* `Metric.IsCover.le_add_of_isMaxOn_of_local_bound`: a bound on the loss at feasible points
  within `δ` of a given point also bounds the loss at a cover maximizer.
* `Metric.IsCover.sub_le_mul_of_isMaxOn`: the loss relative to a maximizer over `S` is at most
  `L * δ`.
* `Metric.IsCover.exists_isMaxOn_le_add_mul`: a finite nonempty cover has a maximizer `g` with
  every value on `S` at most `f g + L * δ`.
-/

@[expose] public section

open scoped NNReal

namespace Metric

variable {X : Type*} [PseudoMetricSpace X] {δ L : ℝ≥0} {S G : Set X} {f : X → ℝ}

/-- If every feasible `q` within `δ` of `p` satisfies `f p ≤ f q + ε`, then `f p ≤ f g + ε`
for a maximizer `g` over a `δ`-cover `G ⊆ S`. -/
theorem IsCover.le_add_of_isMaxOn_of_local_bound (hG : IsCover δ S G) (hGS : G ⊆ S)
    {g : X} (hg : IsMaxOn f G g) {p : X} (hp : p ∈ S) {ε : ℝ}
    (hlocal : ∀ q ∈ S, dist p q ≤ δ → f p ≤ f q + ε) : f p ≤ f g + ε := by
  obtain ⟨q, hq, hpq⟩ : ∃ q ∈ G, dist p q ≤ δ := by
    simpa using hG.subset_iUnion_closedBall hp
  exact (hlocal q (hGS hq) hpq).trans (add_le_add (hg hq) le_rfl)

/-- If `g` maximizes an `L`-Lipschitz function `f` over a `δ`-cover `G ⊆ S` of `S`, then every
value of `f` on `S` is at most `f g + L * δ`. The grid maximizer itself need not be compared with
a maximizer over `S`, which may not exist. -/
theorem IsCover.le_add_mul_of_isMaxOn (hG : IsCover δ S G) (hGS : G ⊆ S)
    (hf : LipschitzOnWith L f S) {g : X} (hg : IsMaxOn f G g) {p : X} (hp : p ∈ S) :
    f p ≤ f g + L * δ := by
  refine hG.le_add_of_isMaxOn_of_local_bound hGS hg hp fun q hq hpq ↦ ?_
  exact (hf.le_add_mul hp hq).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hpq L.coe_nonneg))

/-- Relative to a maximizer `p` of `f` over `S`, a feasible maximizer over a `δ`-cover loses
between `0` and `L * δ`. -/
theorem IsCover.sub_le_mul_of_isMaxOn (hG : IsCover δ S G) (hGS : G ⊆ S)
    (hf : LipschitzOnWith L f S) {g : X} (hg : IsMaxOn f G g) (hgG : g ∈ G) {p : X}
    (hp : p ∈ S) (hpS : IsMaxOn f S p) :
    0 ≤ f p - f g ∧ f p - f g ≤ L * δ :=
  ⟨sub_nonneg.mpr (hpS (hGS hgG)),
    sub_le_iff_le_add'.mpr (hG.le_add_mul_of_isMaxOn hGS hf hg hp)⟩

/-- A finite nonempty `δ`-cover `G ⊆ S` of `S` has a maximizer `g` of `f`, and every value of `f`
on `S` is at most `f g + L * δ`. -/
theorem IsCover.exists_isMaxOn_le_add_mul (hG : IsCover δ S G) (hGS : G ⊆ S)
    (hfin : G.Finite) (hne : G.Nonempty) (hf : LipschitzOnWith L f S) :
    ∃ g ∈ G, IsMaxOn f G g ∧ ∀ p ∈ S, f p ≤ f g + L * δ := by
  obtain ⟨g, hgG, hg⟩ := Set.exists_max_image G f hfin hne
  exact ⟨g, hgG, hg, fun p hp ↦ hG.le_add_mul_of_isMaxOn hGS hf hg hp⟩

end Metric
