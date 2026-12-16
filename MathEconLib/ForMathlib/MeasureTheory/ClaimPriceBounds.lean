/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.ForMathlib.MeasureTheory.FatouMartingale

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Upper prices and adding a bounded claim

For a subspace with at least one equivalent pricing law, the upper bounds on
expectations of a claim are exactly the cash amounts covering it after completion
by lower-bounded limits. This statement does not require attainment of the
largest expectation.

For an asset available at arbitrary dates, insert the net payoff of a static
claim into the span of elementary gains. Absence of a nonzero positive payoff
after completion tests whether a candidate quote is realized by an equivalent
martingale law. There is a unique such quote precisely for claims approximable in
mean under every equivalent martingale law.
-/

open Filter Set
open scoped ENNReal

namespace MeasureTheory

variable {Ω J ι : Type*} {m : MeasurableSpace Ω} [Preorder ι]
    {P Q : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ι m} {X : J → ι → Ω → ℝ}

omit [IsProbabilityMeasure P] in
private lemma integrable_bounded_of_ac [IsProbabilityMeasure Q] (h : Q ≪ P)
    (f : Lp ℝ ∞ P) : Integrable f Q := by
  refine Integrable.of_bound (Lp.stronglyMeasurable f).aestronglyMeasurable ‖f‖ (h.ae_le ?_)
  change ∀ᵐ ω ∂P, ‖f ω‖ ≤ ‖f‖
  simpa only [Lp.norm_def, toReal_eLpNorm] using ae_le_lpNorm_exponent_top (Lp.memLp f)

private lemma integral_net [IsProbabilityMeasure Q] (h : Q ≪ P)
    (f : Lp ℝ ∞ P) (a : ℝ) :
    (∫ ω, (f - Lp.const ∞ P a : Lp ℝ ∞ P) ω ∂Q) = (∫ ω, f ω ∂Q) - a := by
  have he : (f - Lp.const ∞ P a : Lp ℝ ∞ P) =ᵐ[P] fun ω ↦ f ω - a := by
    filter_upwards [Lp.coeFn_sub f (Lp.const ∞ P a), Lp.coeFn_const ∞ P a] with ω h₁ h₂
    rw [h₁, Pi.sub_apply, h₂, Function.const_apply]
  rw [integral_congr_ae (h.ae_eq he), integral_sub (integrable_bounded_of_ac h f)
    (integrable_const _), integral_const, probReal_univ, one_smul]

/-- **Upper pricing duality with Fatou closure.** A cash amount covers a claim
in the completed lower cone exactly when it bounds all equivalent valuations. -/
public theorem fatouClosure_sub_const_iff_le
    (K : Submodule ℝ (Lp ℝ ∞ P))
    (hex : ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      ∀ g ∈ K, ∫ ω, g ω ∂Q = 0) (f : Lp ℝ ∞ P) (a : ℝ) :
    Lp.FatouClosure {x | ∃ g ∈ K, x ≤ g} (f - Lp.const ∞ P a) ↔
    ∀ Q : Measure Ω, IsProbabilityMeasure Q → Q ≪ P → P ≪ Q →
      (∀ g ∈ K, ∫ ω, g ω ∂Q = 0) → (∫ ω, f ω ∂Q) ≤ a := by
  rw [Lp.fatouClosure_lower_iff, mem_weakStarClosure_lower_iff K hex]
  constructor
  · intro h Q hQ hr hp hg
    have hi := h Q hQ hr hp hg
    rwa [integral_net hr, sub_nonpos] at hi
  · intro h Q hQ hr hp hg
    rw [integral_net hr, sub_nonpos]
    exact h Q hQ hr hp hg

/-- **Issue-price criterion.** Add one bounded claim at price `a` to an
arbitrary family of trading gains. A pricing law realizes the price exactly
when the augmented space passes the lower-bounded limit test. -/
public theorem exists_equivalent_probability_with_price_iff
    (G : Set (Lp ℝ ∞ P)) (f : Lp ℝ ∞ P) (a : ℝ) :
    (∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      (∀ g ∈ G, ∫ ω, g ω ∂Q = 0) ∧ (∫ ω, f ω ∂Q) = a) ↔
    ∀ x : Lp ℝ ∞ P, 0 ≤ x → Lp.FatouClosure
      {y | ∃ g ∈ Submodule.span ℝ (insert (f - Lp.const ∞ P a) G), y ≤ g} x → x = 0 := by
  rw [← exists_equivalent_probability_iff_fatouClosure]
  refine exists_congr fun Q ↦ and_congr_right fun hQ ↦ and_congr_right fun hr ↦
    and_congr_right fun hp ↦ ?_
  rw [integral_zero_on_span_iff hr hp, forall_mem_insert, integral_net hr, sub_eq_zero, and_comm]

/-- A static claim priced in a market with arbitrary trading dates. -/
public theorem exists_equivalent_martingale_with_price_iff
    (ha : ∀ j, StronglyAdapted 𝓕 (X j))
    (hb : ∀ j t, ∃ C : ℝ, ∀ᵐ ω ∂P, ‖X j t ω‖ ≤ C)
    (f : Lp ℝ ∞ P) (a : ℝ) :
    (∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      (∀ j, Martingale (X j) 𝓕 Q) ∧ (∫ ω, f ω ∂Q) = a) ↔
    ∀ x : Lp ℝ ∞ P, 0 ≤ x → Lp.FatouClosure
      {y | ∃ g ∈ Submodule.span ℝ (insert (f - Lp.const ∞ P a)
        (𝓕.elementaryIncrements X P)), y ≤ g} x → x = 0 := by
  rw [← exists_equivalent_probability_with_price_iff]
  refine exists_congr fun Q ↦ and_congr_right fun hQ ↦ and_congr_right fun hr ↦
    and_congr_right fun _ ↦ ?_
  rw [martingale_iff_integral_elementaryIncrements_eq_zero hr ha hb]

/-- **A unique quote for one bounded claim.** Given existence, exactly one
issue price passes the test if and only if cash and elementary gains approximate
that claim in every consistent law's `L¹` norm. -/
public theorem existsUnique_issuePrice_iff_mem_closure_tradingSpan
    (ha : ∀ j, StronglyAdapted 𝓕 (X j))
    (hb : ∀ j t, ∃ C : ℝ, ∀ᵐ ω ∂P, ‖X j t ω‖ ≤ C)
    (hex : ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      ∀ j, Martingale (X j) 𝓕 Q) (f : Lp ℝ ∞ P) :
    (∃! a : ℝ, ∀ x : Lp ℝ ∞ P, 0 ≤ x → Lp.FatouClosure
      {y | ∃ g ∈ Submodule.span ℝ (insert (f - Lp.const ∞ P a)
        (𝓕.elementaryIncrements X P)), y ≤ g} x → x = 0) ↔
    ∀ (Q : Measure Ω) (_ : IsProbabilityMeasure Q), Q ≪ P → P ≪ Q →
      (∀ j, Martingale (X j) 𝓕 Q) →
        ∃ g ∈ closure (𝓕.tradingSpan X Q : Set (Lp ℝ 1 Q)), g =ᵐ[Q] f := by
  rw [← existsUnique_price_iff_mem_closure_tradingSpan hex]
  have h := exists_equivalent_martingale_with_price_iff ha hb f
  constructor
  · rintro ⟨a, h₁, hu⟩
    obtain ⟨R, hR, hr, hp, hm, he⟩ := (h a).mpr h₁
    refine ⟨a, fun Q hQ hq hpq hn ↦ ⟨integrable_bounded_of_ac hq f, ?_⟩, ?_⟩
    · exact hu _ ((h _).mp ⟨Q, hQ, hq, hpq, hn, rfl⟩)
    · exact fun b hb' ↦ (hb' R hR hr hp hm).2.symm.trans he
  · rintro ⟨a, h₁, _⟩
    obtain ⟨R, hR, hr, hp, hm⟩ := hex
    refine ⟨a, (h a).mp ⟨R, hR, hr, hp, hm, (h₁ R hR hr hp hm).2⟩, ?_⟩
    intro b hb'
    obtain ⟨Q, hQ, hq, hpq, hn, he⟩ := (h b).mpr hb'
    exact he.symm.trans (h₁ Q hQ hq hpq hn).2

end MeasureTheory
