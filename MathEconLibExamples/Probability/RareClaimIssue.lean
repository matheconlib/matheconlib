/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.ForMathlib.MeasureTheory.ClaimPriceBounds
public import MathEconLibExamples.Probability.RareClaimDensity

/-!
# The upper endpoint passes the issue-price test

A unit payment in state zero has a half-open set of valuations in the rare-claim
market. The issue-price test gives precisely the same set, even after allowing
iterated limits with a common lower bound at each step. At the upper endpoint the
cash amount just suffices to cover the claim in the completed cone.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace MathEconLib.Examples.RareClaims

/-- The additional payment in state zero. -/
noncomputable def claim : Lp ℝ ∞ law :=
  indicatorConstLp ∞ (measurableSet_singleton 0) (measure_ne_top law _) (1 : ℝ)

/-- Its expected payoff is the mass of state zero. -/
theorem mean_claim (Q : Measure ℕ) [IsProbabilityMeasure Q] :
    (∫ ω, claim ω ∂Q) = Q.real {0} := by
  have he : claim =ᵐ[law] ({0} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) :=
    indicatorConstLp_coeFn
  rw [integral_congr_ae ((absolutelyContinuous_law Q).ae_eq he),
    integral_indicator (measurableSet_singleton _), setIntegral_const, smul_eq_mul, mul_one]

theorem bounded_asset (n t : ℕ) : ∃ C : ℝ, ∀ᵐ ω ∂law, ‖asset n t ω‖ ≤ C := by
  by_cases h : t = 0
  · exact ⟨‖quote n‖, ae_of_all _ fun ω ↦ by simp [asset, h]⟩
  let a := 2 * quote n * (1 - ratio n)
  refine ⟨1 + ‖a‖, ae_of_all _ fun ω ↦ ?_⟩
  rw [show asset n t = payoff n by simp [asset, h], payoff, Pi.add_apply]
  apply (norm_add_le _ _).trans
  refine add_le_add ?_ ?_
  · by_cases hw : ω = n + 1 <;> simp [hw]
  · by_cases hw : ω = 0
    · simp [hw, a]
    · rw [Set.indicator_of_notMem (by simpa using hw), norm_zero]
      exact norm_nonneg _

/-- The issue prices passing the limit test include the upper endpoint and
exclude the lower endpoint. -/
theorem issue_prices :
    {a : ℝ | ∀ x : Lp ℝ ∞ law, 0 ≤ x → Lp.FatouClosure
      {y | ∃ g ∈ Submodule.span ℝ (insert (claim - Lp.const ∞ law a)
        (information.elementaryIncrements asset law)), y ≤ g} x → x = 0} = Ioc 0 (1 / 2) := by
  rw [← prices]
  ext a
  simp only [mem_ofPred_eq]
  rw [← exists_equivalent_martingale_with_price_iff adapted bounded_asset]
  exact exists_congr fun Q ↦ and_congr_right fun hQ ↦ by rw [mean_claim]

private theorem pricing_law_iff {Q : Measure ℕ} [IsProbabilityMeasure Q] (h : Q ≪ law)
    (h' : law ≪ Q) :
    (∀ g ∈ Submodule.span ℝ (information.elementaryIncrements asset law),
      ∫ ω, g ω ∂Q = 0) ↔ ∀ n, Martingale (asset n) information Q := by
  rw [integral_zero_on_span_iff h h',
    martingale_iff_integral_elementaryIncrements_eq_zero h adapted bounded_asset]

/-- The least covering cost in the completed lower cone is `1/2`. -/
theorem cover_iff (a : ℝ) :
    Lp.FatouClosure {y | ∃ g ∈ Submodule.span ℝ
      (information.elementaryIncrements asset law), y ≤ g} (claim - Lp.const ∞ law a) ↔
      1 / 2 ≤ a := by
  have hr : law ≪ law := Measure.AbsolutelyContinuous.rfl
  have hl := (pricing_law_iff hr hr).mpr law_martingale
  rw [fatouClosure_sub_const_iff_le _ ⟨law, inferInstance, hr, hr, hl⟩]
  constructor
  · intro h
    simpa only [mean_claim, law_zero] using h law inferInstance hr hr hl
  · intro h Q hQ hqp hpq hzero
    rw [mean_claim]
    exact (upper ((pricing_law_iff hqp hpq).mp hzero)).trans h

end MathEconLib.Examples.RareClaims
