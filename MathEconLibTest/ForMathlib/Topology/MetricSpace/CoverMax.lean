/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

import MathEconLib.ForMathlib.Topology.MetricSpace.CoverMax

/-!
# Maximizing over a cover: API checks

These checks pin the hypotheses of the cover comparison. The grid maximizer need not lie in the
grid for the upper bound, and finiteness appears only where a maximizer is produced.
-/

open scoped NNReal

namespace CoverMaxCompatibility

variable {X : Type*} [PseudoMetricSpace X] {δ L : ℝ≥0} {S G : Set X} {f : X → ℝ}

/-- The bound needs no membership `g ∈ G` and no finiteness. -/
example (hG : Metric.IsCover δ S G) (hGS : G ⊆ S) (hf : LipschitzOnWith L f S) {g : X}
    (hg : IsMaxOn f G g) {p : X} (hp : p ∈ S) : f p ≤ f g + L * δ :=
  hG.le_add_mul_of_isMaxOn hGS hf hg hp

/-- Against a maximizer over `S`, the loss lies between `0` and `L * δ`. -/
example (hG : Metric.IsCover δ S G) (hGS : G ⊆ S) (hf : LipschitzOnWith L f S) {g : X}
    (hg : IsMaxOn f G g) (hgG : g ∈ G) {p : X} (hp : p ∈ S) (hpS : IsMaxOn f S p) :
    0 ≤ f p - f g ∧ f p - f g ≤ L * δ :=
  hG.sub_le_mul_of_isMaxOn hGS hf hg hgG hp hpS

/-- Finiteness and nonemptiness produce a grid maximizer. -/
example (hG : Metric.IsCover δ S G) (hGS : G ⊆ S) (hfin : G.Finite) (hne : G.Nonempty)
    (hf : LipschitzOnWith L f S) :
    ∃ g ∈ G, IsMaxOn f G g ∧ ∀ p ∈ S, f p ≤ f g + L * δ :=
  hG.exists_isMaxOn_le_add_mul hGS hfin hne hf

/-- With an empty grid, the cover hypothesis forces `S = ∅`, so the bound is vacuous rather
than false. -/
example (hG : Metric.IsCover δ S (∅ : Set X)) : S = ∅ :=
  Metric.isCover_empty_right.mp hG

end CoverMaxCompatibility
