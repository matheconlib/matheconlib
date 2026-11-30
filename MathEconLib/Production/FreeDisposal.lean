/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Production.ProfitDomain
public import MathEconLib.Production.Recovery
public import Mathlib.Analysis.Normed.Module.Convex

/-! # Free disposal and monotone effective prices -/

public section

namespace MathEconLib.Production

/-- A nonempty closed convex technology admits free disposal exactly when every continuous
price with bounded profit respects the netput order. Closed convexity allows the technology
to be recovered from these prices and their valid upper bounds. -/
theorem isLowerSet_iff_monotone_of_mem_profitDomain {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [PartialOrder E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    {Y : Set E} (hY : Y.Nonempty) (hc : IsClosed Y) (hv : Convex ℝ Y) :
    IsLowerSet Y ↔ ∀ p ∈ profitDomain Y, Monotone p := by
  constructor
  · intro hl p hp x y hxy
    have h := nonneg_of_mem_profitDomain_of_isLowerSet hY hl hp (sub_nonneg.2 hxy)
    simpa only [map_sub, sub_nonneg] using h
  · intro hm
    rw [eq_observedHull_validPriceBounds hc hv]
    apply isLowerSet_observedHull
    exact fun b ↦ hm b.val.1 (mem_profitDomain_iff.2 ⟨b.val.2, b.property⟩)

end MathEconLib.Production
