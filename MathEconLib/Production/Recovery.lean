/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Production.ProfitObservations
public import Mathlib.Analysis.LocallyConvex.Separation

/-! # Recovery of a production set from profit bounds

An indexed family of valid price bounds identifies the technology as its halfspace
envelope precisely when every infeasible netput violates a bound. Separation supplies
such a family for closed convex technologies, even when profits can be unbounded.
-/

@[expose] public section

namespace MathEconLib.Production

variable {T E : Type*} [AddCommGroup E] [Module ℝ E]
variable (p : T → E →ₗ[ℝ] ℝ) (v : T → ℝ) {Y : Set E}

/-- Valid upper bounds recover the technology exactly when every outside netput
strictly violates at least one price bound. Bounds need not be attained. -/
theorem eq_observedHull_iff_of_upper_bounds (h : Y ⊆ observedHull p v) :
    Y = observedHull p v ↔ ∀ x ∉ Y, ∃ t, v t < p t x := by
  classical
  constructor
  · rintro rfl x hx
    simpa [observedHull] using hx
  · intro hsep
    apply Set.Subset.antisymm h
    intro x hx
    by_contra hout
    obtain ⟨t, ht⟩ := hsep x hout
    exact ht.not_ge (hx t)

/-- A firm attaining each observed profit is recovered from the observations exactly
when every outside netput exceeds some observed profit at its reported price. -/
theorem eq_observedHull_iff_of_attainsReports (h : AttainsReports p v Y) :
    Y = observedHull p v ↔ ∀ x ∉ Y, ∃ t, v t < p t x :=
  eq_observedHull_iff_of_upper_bounds p v (subset_observedHull_of_attainsReports p v h)

variable [TopologicalSpace E]

/-- Continuous prices paired with finite upper bounds on the firm's revenue.
A price with unbounded revenue contributes no such pair. -/
def ValidPriceBound (Y : Set E) :=
  {b : (E →L[ℝ] ℝ) × ℝ // ∀ y ∈ Y, b.1 y ≤ b.2}

/-- Every closed convex technology in a real locally convex space is the intersection
of all its valid continuous-price halfspaces. No boundedness or attainment is required. -/
theorem eq_observedHull_validPriceBounds [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] (hc : IsClosed Y) (hv : Convex ℝ Y) :
    Y = observedHull (fun b : ValidPriceBound Y ↦ b.val.1.toLinearMap) (fun b ↦ b.val.2) := by
  have h := RCLike.iInter_halfSpaces_eq' (𝕜 := ℝ) hv hc
  conv_lhs => rw [← h]
  ext x
  simp only [Set.mem_iInter, RCLike.re_to_real, observedHull, Set.mem_ofPred_eq,
    ContinuousLinearMap.coe_coe, ValidPriceBound, Subtype.forall, Prod.forall]

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- For any technology, the full set of valid continuous price bounds identifies
its closed convex hull. Technologies may be nonconvex, unbounded, or empty. -/
theorem observedHull_validPriceBounds_eq_closure_convexHull (Y : Set E) :
    observedHull (fun b : ValidPriceBound Y ↦ b.val.1.toLinearMap) (fun b ↦ b.val.2) =
      closure (convexHull ℝ Y) := by
  have hsub : Y ⊆ closure (convexHull ℝ Y) :=
    (subset_convexHull ℝ Y).trans subset_closure
  apply Set.Subset.antisymm
  · intro x hx
    rw [eq_observedHull_validPriceBounds isClosed_closure (convex_convexHull ℝ Y).closure]
    exact fun b ↦ hx ⟨b.val, fun y hy ↦ b.property y (hsub hy)⟩
  · apply closure_minimal
    · exact convexHull_min (fun y hy b ↦ b.property y hy) (convex_observedHull _ _)
    · exact isClosed_observedHull _ _ (fun b ↦ b.val.1.continuous)

/-- Exact recovery from every valid continuous price bound characterizes closed
convex technologies. -/
theorem eq_observedHull_validPriceBounds_iff (Y : Set E) :
    Y = observedHull (fun b : ValidPriceBound Y ↦ b.val.1.toLinearMap) (fun b ↦ b.val.2) ↔
      IsClosed Y ∧ Convex ℝ Y := by
  constructor
  · intro h
    rw [observedHull_validPriceBounds_eq_closure_convexHull] at h
    exact ⟨h ▸ isClosed_closure, h ▸ (convex_convexHull ℝ Y).closure⟩
  · rintro ⟨hc, hv⟩
    exact eq_observedHull_validPriceBounds hc hv

end MathEconLib.Production
