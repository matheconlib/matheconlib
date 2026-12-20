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

/-- Full-bound recovery transports the algebraic disposal characterization to a
nonempty closed convex technology. -/
theorem admitsDisposal_iff_nonneg_of_mem_profitDomain {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Y D : Set E} (hY : Y.Nonempty) (hc : IsClosed Y)
    (hv : Convex ℝ Y) :
    AdmitsDisposal Y D ↔ ∀ p ∈ profitDomain Y, ∀ d ∈ D, 0 ≤ p d := by
  have he := eq_observedHull_validPriceBounds hc hv
  rw [he] at hY ⊢
  rw [admitsDisposal_observedHull_iff _ _ D hY]
  rw [← he]
  constructor
  · intro h p hp d hd
    obtain ⟨b, hb⟩ := mem_profitDomain_iff.mp hp
    exact h ⟨(p, b), hb⟩ d hd
  · intro h b d hd
    exact h b.val.1 (mem_profitDomain_iff.mpr ⟨b.val.2, b.property⟩) d hd

/-- Discarding the positive cone is the usual order-theoretic free disposal. -/
theorem admitsDisposal_Ici_zero_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [PartialOrder E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] {Y : Set E} :
    AdmitsDisposal Y (Set.Ici 0) ↔ IsLowerSet Y := by
  constructor
  · intro h x y hxy hy
    have hm := h hy (sub_nonneg.mpr hxy) (t := 1) zero_le_one
    simpa using hm
  · intro h y hy d hd t ht
    exact h (sub_le_self _ (smul_nonneg ht hd)) hy

/-- A nonempty closed convex technology admits free disposal exactly when every continuous
price with bounded profit respects the netput order. -/
theorem isLowerSet_iff_monotone_of_mem_profitDomain {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [PartialOrder E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    {Y : Set E} (hY : Y.Nonempty) (hc : IsClosed Y) (hv : Convex ℝ Y) :
    IsLowerSet Y ↔ ∀ p ∈ profitDomain Y, Monotone p := by
  rw [← admitsDisposal_Ici_zero_iff,
    admitsDisposal_iff_nonneg_of_mem_profitDomain hY hc hv]
  constructor
  · intro h p hp x y hxy
    have hn := h p hp (y - x) (sub_nonneg.mpr hxy)
    simpa only [map_sub, sub_nonneg] using hn
  · intro h p hp d hd
    simpa only [map_zero] using h p hp hd

end MathEconLib.Production
