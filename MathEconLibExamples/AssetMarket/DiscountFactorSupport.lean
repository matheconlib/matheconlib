/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

public import MathEconLib.AssetMarket.DiscountFactorSupport
public import MathEconLibExamples.AssetMarket.DiscountFactor

import Mathlib.Tactic.NormNum

/-!
# A market that spans the positive-probability states

Only the first Arrow claim trades, at price one. The prior assigns probability
one to the first state. The market cannot replicate all two-state payoffs, but
it can replicate every payoff on the support, so its pricing factors agree
almost surely.
-/

@[expose] public section

open MathEconLib.AssetMarket MathEconLib.Probability

namespace MathEconLib.Examples.NullState

/-- The only asset pays one in the first state and zero in the second. -/
noncomputable def firstArrow : Market Unit (Fin 2) where
  price _ := 1
  payoff := Matrix.of fun ω _ ↦ if ω = 0 then 1 else 0

private theorem firstArrow_delivery (θ : Unit → ℝ) (ω : Fin 2) :
    firstArrow.delivery θ ω = (if ω = 0 then 1 else 0) * θ () := by
  simp [Market.delivery_apply, firstArrow, Matrix.mulVec, dotProduct]

/-- The constant factor one prices the first Arrow claim. -/
theorem firstArrow_isSDF : firstArrow.IsSDF prior 1 := by
  rw [Market.isSDF_iff_isStatePrice, Market.isStatePrice_iff_forall_asset]
  intro a
  norm_num [firstArrow, prior, FinDist.pure_pmf, dotProduct, Fin.sum_univ_two, Matrix.col]

/-- The market cannot deliver one unit in the second state. -/
theorem firstArrow_incomplete : ¬firstArrow.IsComplete := by
  intro h
  obtain ⟨θ, hθ⟩ := (firstArrow.isComplete_iff_surjective.mp h) 1
  have h₁ := congrFun hθ (1 : Fin 2)
  simp [firstArrow_delivery] at h₁

private theorem zero_mem_priorSupport : (0 : Fin 2) ∈ prior.support :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [prior]⟩

/-- Choosing the holding to match the payoff in the first state spans the support. -/
theorem firstArrow_deliveryOnSupport_surjective :
    Function.Surjective (firstArrow.deliveryOnSupport prior) := by
  intro y
  let zeroState : ↥prior.support := ⟨0, zero_mem_priorSupport⟩
  refine ⟨fun _ ↦ y zeroState, ?_⟩
  funext ω
  have hω : (ω : Fin 2) = 0 := by
    by_contra h
    have hpos : 0 < prior.pmf ω := (Finset.mem_filter.mp ω.property).2
    simp [prior, Ne.symm h] at hpos
  have he : ω = zeroState := Subtype.ext hω
  subst ω
  simp [firstArrow_delivery, zeroState]

/-- Almost-sure uniqueness holds in this incomplete market. -/
theorem firstArrow_sdf_ae_eq {m n : Fin 2 → ℝ}
    (hm : firstArrow.IsSDF prior m) (hn : firstArrow.IsSDF prior n) :
    m =ᵐ[prior.toMeasure] n :=
  (firstArrow.surjective_deliveryOnSupport_iff_forall_ae_eq_isSDF
    prior ⟨1, firstArrow_isSDF⟩).mp firstArrow_deliveryOnSupport_surjective m n hm hn

end MathEconLib.Examples.NullState
