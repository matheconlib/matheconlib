/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLibExamples.Probability.RareClaimMarket

/-!
# Density under one equivalent martingale law is insufficient

The reference probability is the unique law giving the maximal value to the
state-zero claim. Its trading span is dense in `L¹` by extremality. Every other
equivalent martingale law gives positive weight to the reference law in a
nontrivial mixture. Its trading span fails to be dense. Thus checking density
under one selected equivalent martingale law would not characterize uniqueness.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace MathEconLib.Examples.RareClaims

noncomputable section

variable {M : Measure ℕ} [IsProbabilityMeasure M]

private lemma martingale_of_tests
    (h : ∀ g : information.eventIncrements asset, (∫ ω, g.val ω ∂M) = ∫ ω, g.val ω ∂law) :
    ∀ n, Martingale (asset n) information M := by
  refine martingale_of_integral_eventIncrements_eq_zero adapted ?_ ?_
  · intro n t
    unfold asset
    split
    · exact integrable_const _
    · exact integrable_payoff n
  · exact fun g hg ↦ (h ⟨g, hg⟩).trans
      (integrable_integral_eq_zero_of_mem_eventIncrements law_martingale hg).2

/-- A midpoint attaining the maximal state-zero price can have only one pair of
component laws. Consequently the trading span is dense under `law`. -/
theorem dense_law : Dense (information.tradingSpan asset law : Set (Lp ℝ 1 law)) := by
  apply (dense_momentSpan_iff (Y := fun g : information.eventIncrements asset ↦ g.val)
    (fun g ↦ (integrable_integral_eq_zero_of_mem_eventIncrements law_martingale g.property).1)).mpr
  intro R S hR hS he hr hs
  have h₁ := martingale_of_tests hr
  have h₂ := martingale_of_tests hs
  have hs0 : R.real {0} + S.real {0} = 1 := by
    rw [← measureReal_add_apply, he, measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ← measureReal_def, law_zero]
    norm_num
  have hr0 := upper h₁
  have ht0 := upper h₂
  exact ⟨eq_of_zero h₁ law_martingale (by rw [law_zero]; linarith),
    eq_of_zero h₂ law_martingale (by rw [law_zero]; linarith)⟩

/-- Every common martingale law is the mixture with twice its state-zero price as
weight on the reference probability. -/
theorem eq_blend (hm : ∀ n, Martingale (asset n) information M) :
    M = blend (2 * M.real {0}) := by
  have ht : 2 * M.real {0} ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by linarith [upper hm]⟩
  have := probability_blend ht
  apply eq_of_zero hm (blend_martingale ht)
  rw [blend_real ht, law_zero, tail_zero]
  ring

private lemma dominated {t : ℝ} (h : 0 < t) :
    law ≤ (ENNReal.ofReal t)⁻¹ • blend t := by
  intro A
  rw [smul_apply, smul_eq_mul, blend, add_apply, smul_apply, smul_eq_mul]
  calc
    law A = (ENNReal.ofReal t)⁻¹ * (ENNReal.ofReal t * law A) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h).ne'
        ENNReal.ofReal_ne_top, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left le_self_add bot_le

/-- Exactly one of the equivalent common martingale probabilities has a dense
trading span. All other prices in `(0, 1/2)` give nondense spans. -/
theorem dense_iff_eq_law (hac : law ≪ M) (hm : ∀ n, Martingale (asset n) information M) :
    Dense (information.tradingSpan asset M : Set (Lp ℝ 1 M)) ↔ M = law := by
  constructor
  · intro hd
    have hp : 0 < M.real {0} := by
      refine ENNReal.toReal_pos ?_ (measure_ne_top M _)
      exact fun h ↦ (law_pos 0).ne' (by simp [measureReal_def, hac h])
    have hb : law ≤ (ENNReal.ofReal (2 * M.real {0}))⁻¹ • M := by
      have h := dominated (show 0 < 2 * M.real {0} by positivity)
      rwa [← eq_blend hm] at h
    refine (eq_of_dense_momentSpan (Y := fun g : information.eventIncrements asset ↦ g.val)
      hd (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne') hb ?_).symm
    intro g
    exact (integrable_integral_eq_zero_of_mem_eventIncrements law_martingale g.property).2.trans
      (integrable_integral_eq_zero_of_mem_eventIncrements hm g.property).2.symm
  · rintro rfl
    exact dense_law

/-- A dense span under one law can coexist with a continuum of valuations. -/
theorem nonunique : ¬∃! M : Measure ℕ, IsProbabilityMeasure M ∧ M ≪ law ∧ law ≪ M ∧
    ∀ n, Martingale (asset n) information M := by
  intro hu
  have h : (1 / 4 : ℝ) ∈ Ioc 0 (1 / 2) := by constructor <;> norm_num
  rw [← prices] at h
  obtain ⟨R, hr, hr', hr'', hm, he⟩ := h
  have hR : R = law := hu.unique ⟨hr, hr', hr'', hm⟩
    ⟨inferInstance, Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl,
      law_martingale⟩
  rw [hR, law_zero] at he
  norm_num at he

/-- The state-zero claim is a limit of traded payoffs under `law`, where the span is dense. It is
not one under every equivalent martingale law, because its expectation is `1 / 2` under `law` and
`1 / 4` under another such law, so the claim has no common price. -/
theorem stateZero_mem_closure_law_not_forall :
    (∃ g ∈ closure (information.tradingSpan asset law : Set (Lp ℝ 1 law)),
      g =ᵐ[law] ({0} : Set ℕ).indicator 1) ∧
    ¬∀ (Q : Measure ℕ) (_ : IsProbabilityMeasure Q), Q ≪ law → law ≪ Q →
      (∀ n, Martingale (asset n) information Q) →
        ∃ g ∈ closure (information.tradingSpan asset Q : Set (Lp ℝ 1 Q)),
          g =ᵐ[Q] ({0} : Set ℕ).indicator 1 := by
  have hi : Integrable (({0} : Set ℕ).indicator (1 : ℕ → ℝ)) law :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_singleton 0)
  refine ⟨⟨hi.toL1 _, by rw [dense_law.closure_eq]; exact mem_univ _, hi.coeFn_toL1⟩, fun h ↦ ?_⟩
  obtain ⟨a, ha, -⟩ := (existsUnique_price_iff_mem_closure_tradingSpan
    ⟨law, inferInstance, Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl,
      law_martingale⟩ _).mpr h
  have hq : (1 / 4 : ℝ) ∈ Ioc 0 (1 / 2) := by constructor <;> norm_num
  rw [← prices] at hq
  obtain ⟨M, hM, h₁, h₂, hm, he⟩ := hq
  have e₁ := (ha law inferInstance Measure.AbsolutelyContinuous.rfl
    Measure.AbsolutelyContinuous.rfl law_martingale).2
  have e₂ := (ha M hM h₁ h₂ hm).2
  rw [integral_indicator_one (measurableSet_singleton 0)] at e₁ e₂
  rw [law_zero] at e₁
  rw [he] at e₂
  linarith

end

end MathEconLib.Examples.RareClaims
