/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

public import MathEconLib.Mechanism.PayoffEquivalence
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The interim surplus bound for multigood bilateral trade

The result takes the two interim welfare functions and their supporting linear forms as inputs.
Under independent beliefs, the interim form of the budget is expected welfare less the two
expected truthful utilities. The common linear supports pin down those utilities up to two
constants, so interim participation bounds the surplus. The bound is attained at the interim
level by shifting each welfare function by its minimum.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace MathEconLib.BilateralTrade

private theorem integral_eq_integral_add_anchor {T : Type*} [AddCommGroup T] [Module ℝ T]
    [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ] {D : Set T} {u w : T → ℝ}
    {l : T → T →ₗ[ℝ] ℝ} (hD : Convex ℝ D) (hμ : ∀ᵐ t ∂μ, t ∈ D)
    (hu : ∀ x ∈ D, ∀ y ∈ D, u x + l x (y - x) ≤ u y)
    (hw : ∀ x ∈ D, ∀ y ∈ D, w x + l x (y - x) ≤ w y)
    (hint : Integrable w μ) {a : T} (ha : a ∈ D) :
    (∫ t, u t ∂μ) = (∫ t, w t ∂μ) + (u a - w a) := by
  calc
    _ = ∫ t, (w t + (u a - w a)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hμ] with t ht
      have h := Mechanism.sub_eq_sub_of_common_linear_supports hD hu hw ha ht
      linarith only [h]
    _ = _ := by
      rw [integral_add hint (integrable_const (u a - w a))]
      simp

private theorem shifted_supports {T : Type*} [AddCommGroup T] [Module ℝ T]
    {D : Set T} {w : T → ℝ} {l : T → T →ₗ[ℝ] ℝ}
    (hw : ∀ x ∈ D, ∀ y ∈ D, w x + l x (y - x) ≤ w y) (k : ℝ)
    (x : T) (hx : x ∈ D) (y : T) (hy : y ∈ D) :
    (w x - k) + l x (y - x) ≤ w y - k := by
  linarith only [hw x hx y hy]

/-- Among pairs of nonnegative interim utilities with the same supporting linear forms as the
conditional welfare functions, the largest expected welfare less expected utilities is the sum
of the two minimum conditional welfares less expected welfare. The maximizing utilities equal
the respective welfare functions minus their minima. -/
theorem isGreatest_interimSurplus_of_common_linear_supports
    {V C : Type*} [AddCommGroup V] [Module ℝ V] [MeasurableSpace V]
    [AddCommGroup C] [Module ℝ C] [MeasurableSpace C]
    {μ : Measure V} {ν : Measure C} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {D : Set V} {K : Set C} {wB : V → ℝ} {wS : C → ℝ} {W : ℝ}
    {lB : V → V →ₗ[ℝ] ℝ} {lS : C → C →ₗ[ℝ] ℝ}
    (hD : Convex ℝ D) (hK : Convex ℝ K)
    (hμ : ∀ᵐ v ∂μ, v ∈ D) (hν : ∀ᵐ c ∂ν, c ∈ K)
    (hwB : ∀ x ∈ D, ∀ y ∈ D, wB x + lB x (y - x) ≤ wB y)
    (hwS : ∀ x ∈ K, ∀ y ∈ K, wS x + lS x (y - x) ≤ wS y)
    (hiB : Integrable wB μ) (hiS : Integrable wS ν)
    (hWB : (∫ v, wB v ∂μ) = W) (hWS : (∫ c, wS c ∂ν) = W)
    {v₀ : V} {c₀ : C} (hv₀ : v₀ ∈ D) (hc₀ : c₀ ∈ K)
    (hminB : ∀ v ∈ D, wB v₀ ≤ wB v) (hminS : ∀ c ∈ K, wS c₀ ≤ wS c) :
    IsGreatest
      {s : ℝ | ∃ (uB : V → ℝ) (uS : C → ℝ),
        (∀ x ∈ D, ∀ y ∈ D, uB x + lB x (y - x) ≤ uB y) ∧
        (∀ x ∈ K, ∀ y ∈ K, uS x + lS x (y - x) ≤ uS y) ∧
        (∀ v ∈ D, 0 ≤ uB v) ∧ (∀ c ∈ K, 0 ≤ uS c) ∧
        s = W - (∫ v, uB v ∂μ) - (∫ c, uS c ∂ν)}
      (wB v₀ + wS c₀ - W) := by
  constructor
  · let uB : V → ℝ := fun v ↦ wB v - wB v₀
    let uS : C → ℝ := fun c ↦ wS c - wS c₀
    have huB : ∀ x ∈ D, ∀ y ∈ D, uB x + lB x (y - x) ≤ uB y :=
      shifted_supports hwB (wB v₀)
    have huS : ∀ x ∈ K, ∀ y ∈ K, uS x + lS x (y - x) ≤ uS y :=
      shifted_supports hwS (wS c₀)
    refine ⟨uB, uS, huB, huS, fun v hv ↦ sub_nonneg.mpr (hminB v hv),
      fun c hc ↦ sub_nonneg.mpr (hminS c hc), ?_⟩
    rw [integral_eq_integral_add_anchor hD hμ huB hwB hiB hv₀,
      integral_eq_integral_add_anchor hK hν huS hwS hiS hc₀, hWB, hWS]
    dsimp [uB, uS]
    ring
  · rintro s ⟨uB, uS, huB, huS, hirB, hirS, rfl⟩
    rw [integral_eq_integral_add_anchor hD hμ huB hwB hiB hv₀,
      integral_eq_integral_add_anchor hK hν huS hwS hiS hc₀, hWB, hWS]
    linarith only [hirB v₀ hv₀, hirS c₀ hc₀]


/-- Fubini converts the expected transfer surplus into expected gains from trade less both
traders' expected interim utilities. Here `value` and `cost` are gross terms, `payment` flows
out of the buyer, and `receipt` flows into the seller. -/
theorem integral_transferSurplus_eq_gains_sub_interimUtilities
    {V C : Type*} [MeasurableSpace V] [MeasurableSpace C]
    {μ : Measure V} {ν : Measure C} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {value cost payment receipt : V × C → ℝ}
    (hv : Integrable value (μ.prod ν)) (hc : Integrable cost (μ.prod ν))
    (hp : Integrable payment (μ.prod ν)) (hr : Integrable receipt (μ.prod ν)) :
    (∫ z, (payment z - receipt z) ∂(μ.prod ν)) =
      (∫ z, (value z - cost z) ∂(μ.prod ν)) -
        (∫ v, (∫ c, (value (v, c) - payment (v, c)) ∂ν) ∂μ) -
        ∫ c, (∫ v, (receipt (v, c) - cost (v, c)) ∂μ) ∂ν := by
  rw [← integral_prod (fun z ↦ value z - payment z) (hv.sub hp),
    ← integral_prod_symm (fun z ↦ receipt z - cost z) (hr.sub hc)]
  rw [integral_sub hp hr, integral_sub hv hc, integral_sub hv hp, integral_sub hr hc]
  ring

end MathEconLib.BilateralTrade
