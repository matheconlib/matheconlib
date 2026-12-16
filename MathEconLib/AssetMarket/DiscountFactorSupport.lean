/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

public import MathEconLib.AssetMarket.DiscountFactorMeasure

import MathEconLib.ForMathlib.Analysis.Convex.PositiveValuation

/-!
# Uniqueness of discount factors on the support

With a pricing factor in the relevant class, almost-sure uniqueness is equivalent
to replication of every payoff on states of positive probability. This applies
both to signed and to strictly positive factors.
-/

@[expose] public section

open MathEconLib.Probability MeasureTheory

namespace MathEconLib.AssetMarket.Market

variable {A Ω : Type*} [Fintype A] [Fintype Ω] (M : Market A Ω) (p : FinDist Ω)

/-- Portfolio delivery evaluated only at states of positive probability under `p`. -/
noncomputable def deliveryOnSupport : (A → ℝ) →ₗ[ℝ] (↥p.support → ℝ) :=
  (LinearMap.funLeft ℝ ℝ Subtype.val).comp M.delivery

@[simp] theorem deliveryOnSupport_apply (θ : A → ℝ) (ω : ↥p.support) :
    M.deliveryOnSupport p θ ω = M.delivery θ ω := rfl

private theorem pmf_pos (ω : ↥p.support) : 0 < p.pmf ω :=
  (Finset.mem_filter.mp ω.property).2

private def supportWeights (m : Ω → ℝ) : ↥p.support → ℝ :=
  fun ω ↦ p.pmf ω * m ω

private theorem isSDF_iff_supportWeights (m : Ω → ℝ) :
    M.IsSDF p m ↔
      ∀ θ, M.cost θ = supportWeights p m ⬝ᵥ M.deliveryOnSupport p θ := by
  simp only [IsSDF, p.expect_eq_sum_support, smul_eq_mul, supportWeights, dotProduct,
    deliveryOnSupport_apply, Finset.univ_eq_attach, mul_assoc]
  exact forall_congr' fun θ ↦ by
    rw [Finset.sum_attach p.support (fun ω ↦ p.pmf ω * (m ω * M.delivery θ ω))]

private noncomputable def factorOfSupportWeights (q : ↥p.support → ℝ) (nullValue : ℝ) :
    Ω → ℝ := by
  classical
  exact fun ω ↦ if h : ω ∈ p.support then q ⟨ω, h⟩ / p.pmf ω else nullValue

private theorem supportWeights_factorOfSupportWeights (q : ↥p.support → ℝ) (nullValue : ℝ) :
    supportWeights p (factorOfSupportWeights p q nullValue) = q := by
  funext ω
  unfold supportWeights factorOfSupportWeights
  rw [dite_eq_left ω.property]
  exact mul_div_cancel₀ _ (pmf_pos p ω).ne'

private theorem isSDF_factorOfSupportWeights {q : ↥p.support → ℝ}
    (hq : ∀ θ, M.cost θ = q ⬝ᵥ M.deliveryOnSupport p θ) (nullValue : ℝ) :
    M.IsSDF p (factorOfSupportWeights p q nullValue) := by
  rw [isSDF_iff_supportWeights, supportWeights_factorOfSupportWeights]
  exact hq

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

private theorem ae_eq_iff_supportWeights_eq (m n : Ω → ℝ) :
    m =ᵐ[p.toMeasure] n ↔ supportWeights p m = supportWeights p n := by
  rw [p.ae_eq_iff_eqOn_support]
  constructor
  · intro h
    funext ω
    exact congrArg (p.pmf ω * ·) (h ω.property)
  · intro h ω hω
    exact mul_left_cancel₀ (pmf_pos p ⟨ω, hω⟩).ne' (congrFun h ⟨ω, hω⟩)

/-- Given a signed pricing factor, all signed factors agree almost surely exactly
when all payoffs on positive-mass states can be replicated. -/
theorem surjective_deliveryOnSupport_iff_forall_ae_eq_isSDF (h : ∃ m, M.IsSDF p m) :
    Function.Surjective (M.deliveryOnSupport p) ↔
      ∀ m n, M.IsSDF p m → M.IsSDF p n → m =ᵐ[p.toMeasure] n := by
  obtain ⟨m, hm⟩ := h
  have hp := (M.isSDF_iff_supportWeights p m).mp hm
  have hl := (M.cost.exists_dotProduct_comp_iff (M.deliveryOnSupport p)).mp ⟨_, hp⟩
  rw [← M.cost.existsUnique_dotProduct_comp_iff (M.deliveryOnSupport p) hl]
  constructor
  · intro hu f g hf hg
    exact (ae_eq_iff_supportWeights_eq p f g).mpr
      (hu.unique ((M.isSDF_iff_supportWeights p f).mp hf) ((M.isSDF_iff_supportWeights p g).mp hg))
  · intro hu
    refine ⟨_, hp, fun q hq ↦ ?_⟩
    have hf := M.isSDF_factorOfSupportWeights p hq 0
    have he := (ae_eq_iff_supportWeights_eq p _ m).mp (hu _ m hf hm)
    simpa only [supportWeights_factorOfSupportWeights] using he

/-- Given a strictly positive pricing factor, all strictly positive factors agree
almost surely exactly when all payoffs on positive-mass states can be replicated. -/
theorem surjective_deliveryOnSupport_iff_forall_ae_eq_pos_isSDF
    (h : ∃ m, (∀ ω, 0 < m ω) ∧ M.IsSDF p m) :
    Function.Surjective (M.deliveryOnSupport p) ↔
      ∀ m n, (∀ ω, 0 < m ω) → M.IsSDF p m → (∀ ω, 0 < n ω) → M.IsSDF p n →
        m =ᵐ[p.toMeasure] n := by
  obtain ⟨m, hmpos, hm⟩ := h
  have hp := (M.isSDF_iff_supportWeights p m).mp hm
  have hp_pos : ∀ ω, 0 < supportWeights p m ω := fun ω ↦ mul_pos (pmf_pos p ω) (hmpos ω)
  have hna := (M.cost.exists_pos_dotProduct_comp_iff (M.deliveryOnSupport p)).mp ⟨_, hp_pos, hp⟩
  rw [← M.cost.existsUnique_pos_dotProduct_comp_iff (M.deliveryOnSupport p) hna]
  constructor
  · intro hu f g hfpos hf hgpos hg
    exact (ae_eq_iff_supportWeights_eq p f g).mpr (hu.unique
      ⟨fun ω ↦ mul_pos (pmf_pos p ω) (hfpos ω), (M.isSDF_iff_supportWeights p f).mp hf⟩
      ⟨fun ω ↦ mul_pos (pmf_pos p ω) (hgpos ω), (M.isSDF_iff_supportWeights p g).mp hg⟩)
  · intro hu
    refine ⟨_, ⟨hp_pos, hp⟩, ?_⟩
    rintro q ⟨hqpos, hq⟩
    have hf := M.isSDF_factorOfSupportWeights p hq 1
    have hfpos (ω : Ω) : 0 < factorOfSupportWeights p q 1 ω := by
      unfold factorOfSupportWeights
      split
      · exact div_pos (hqpos ⟨ω, by assumption⟩) (pmf_pos p ⟨ω, by assumption⟩)
      · exact one_pos
    have he := (ae_eq_iff_supportWeights_eq p _ m).mp (hu _ m hfpos hf hmpos hm)
    simpa only [supportWeights_factorOfSupportWeights] using he

end MathEconLib.AssetMarket.Market
