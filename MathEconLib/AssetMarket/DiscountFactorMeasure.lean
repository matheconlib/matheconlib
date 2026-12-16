/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.AssetMarket.DiscountFactor
public import MathEconLib.Probability.FinDist.Measure

/-!
# Equality of discount factors under the induced measure

The finite support criterion gives almost-sure uniqueness for any two pricing factors
of a complete market, even if the reference law assigns zero mass to some states.
-/

open MeasureTheory

namespace MathEconLib

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

namespace Probability.FinDist

/-- For a finite law, almost-sure equality is agreement on every positive-mass state. -/
public theorem ae_eq_iff_eqOn_support (p : FinDist Ω) {V : Type*} {f g : Ω → V} :
    f =ᵐ[p.toMeasure] g ↔ Set.EqOn f g p.support := by
  have hs (ω) : p.toMeasure {ω} ≠ 0 ↔ ω ∈ p.support := by
    rw [toMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    change ENNReal.ofReal (p.pmf ω) ≠ 0 ↔ ω ∈ p.support
    rw [← pos_iff_ne_zero, ENNReal.ofReal_pos, support, Finset.mem_filter,
      and_iff_right (Finset.mem_univ _)]
  change (∀ᵐ ω ∂p.toMeasure, f ω = g ω) ↔ _
  rw [ae_iff_of_countable]
  exact ⟨fun h _ hω ↦ h _ ((hs _).mpr hω), fun h ω hω ↦ h ((hs ω).mp hω)⟩

/-- Two factors induce the same weights precisely when they agree almost surely. -/
public theorem pmf_mul_eq_iff_ae_eq (p : FinDist Ω) (m n : Ω → ℝ) :
    p.pmf * m = p.pmf * n ↔ m =ᵐ[p.toMeasure] n :=
  (p.pmf_mul_eq_iff_eqOn_support m n).trans p.ae_eq_iff_eqOn_support.symm

end Probability.FinDist

namespace AssetMarket.Market

open Probability

/-- Completeness implies uniqueness up to null states for any law under which the
pricing equation has solutions. No sign condition is needed. -/
public theorem IsComplete.ae_eq_of_isSDF {A : Type*} [Fintype A] {M : Market A Ω}
    (h : M.IsComplete) {p : FinDist Ω} {m n : Ω → ℝ}
    (hm : M.IsSDF p m) (hn : M.IsSDF p n) : m =ᵐ[p.toMeasure] n := by
  have hq := (M.isSDF_iff_isStatePrice p m).mp hm
  have hr := (M.isSDF_iff_isStatePrice p n).mp hn
  have hl := M.lawOfOnePrice_iff_exists_isStatePrice.mpr ⟨_, hq⟩
  exact (p.pmf_mul_eq_iff_ae_eq m n).mp
    (((M.isComplete_iff_existsUnique_isStatePrice hl).mp h).unique hq hr)

end AssetMarket.Market

end MathEconLib
