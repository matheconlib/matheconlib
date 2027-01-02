/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Probability.FinDist.PosteriorEnergy

/-!
# Fewest reports preserving quadratic reward

At a fixed prior, each posterior in the support needs its own report. Grouping equal
posteriors attains the bound. Unused fine signals can be sent to any used report.
Sven Hardy Benson suggested this count in #1833.
-/

@[expose] public noncomputable section

namespace MathEconLib.Probability.FinDist

open scoped Classical

variable {Ω S Z : Type*} [Fintype Ω] [Fintype S] [Fintype Z] [DecidableEq Z]

/-- A stochastic channel preserving posterior energy has at least as many positive
reports as there are distinct positive-signal posteriors. -/
theorem posterior_count_le (d : FinDist S) (K : S → FinDist Z)
    (μ : S → FinDist Ω) (ν : Z → FinDist Ω)
    (h : ∀ ω, (jointLaw d K).IsFiberMean Prod.snd
      (fun x ↦ (μ x.1).pmf ω) (fun z ↦ (ν z).pmf ω))
    (he : posteriorEnergy d μ = posteriorEnergy (signalLaw d K) ν) :
    (d.support.image μ).card ≤ (signalLaw d K).support.card := by
  refine le_trans (Finset.card_le_card (t := (signalLaw d K).support.image ν) ?_)
    Finset.card_image_le
  intro b hb
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨z, hz⟩ := (K s).exists_pmf_pos
  have hx : 0 < (jointLaw d K).pmf (s, z) :=
    mul_pos (Finset.mem_filter.mp hs).2 hz
  refine Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
    ((posteriorEnergy_eq_iff d K μ ν h).mp he (s, z) hx).symm⟩
  rw [← probEvent_jointLaw_snd]
  exact lt_of_lt_of_le hx ((jointLaw d K).pmf_le_probEvent _ (x := (s, z)) rfl)

private theorem mean_of_agreement (d : FinDist S) (K : S → FinDist Z)
    (μ : S → FinDist Ω) (ν : Z → FinDist Ω)
    (ha : ∀ x : S × Z, 0 < (jointLaw d K).pmf x → μ x.1 = ν x.2) (ω : Ω) :
    (jointLaw d K).IsFiberMean Prod.snd
      (fun x ↦ (μ x.1).pmf ω) (fun z ↦ (ν z).pmf ω) := by
  intro z hp
  let D := jointLaw d K
  change (D.conditionalOn {x | x.2 = z} hp).expect _ = (ν z).pmf ω
  rw [← (D.conditionalOn _ hp).expect_const ((ν z).pmf ω), expect_eq_sum, expect_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x.2 = z
  · rcases (D.nonneg x).eq_or_lt with h0 | hpos
    · change 0 = D x at h0
      simp only [pmf_eq_coe, conditionalOn_apply, condProb_eq_ite, ← h0,
        zero_div, ite_self, zero_smul]
    · rw [ha x hpos, hx]
  · simp [conditionalOn_apply, condProb_eq_ite, hx]

/-- Report the posterior itself on used signals. The resulting deterministic channel
achieves the minimum report count, including when the fine law has null labels. -/
theorem exists_posterior_compression (d : FinDist S) (μ : S → FinDist Ω) :
    ∃ tag : S → ↥(d.support.image μ),
      (∀ ω, (jointLaw d (fun s ↦ FinDist.pure (tag s))).IsFiberMean Prod.snd
        (fun x ↦ (μ x.1).pmf ω) (fun z ↦ z.val.pmf ω)) ∧
      posteriorEnergy d μ =
        posteriorEnergy (signalLaw d (fun s ↦ FinDist.pure (tag s))) Subtype.val ∧
      (signalLaw d (fun s ↦ FinDist.pure (tag s))).support.card = (d.support.image μ).card := by
  obtain ⟨s₀, hs₀⟩ := d.exists_pmf_pos
  have h₀ : s₀ ∈ d.support := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀⟩
  let tag : S → ↥(d.support.image μ) := fun s ↦
    if hs : s ∈ d.support then ⟨μ s, Finset.mem_image_of_mem μ hs⟩
    else ⟨μ s₀, Finset.mem_image_of_mem μ h₀⟩
  let K := fun s ↦ FinDist.pure (tag s)
  have ha : ∀ x, 0 < (jointLaw d K).pmf x → μ x.1 = x.2.val := by
    rintro ⟨s, z⟩ hx
    change 0 < d.pmf s * (FinDist.pure (tag s)).pmf z at hx
    have hs : s ∈ d.support := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, pos_of_mul_pos_left hx ((K s).nonneg z)⟩
    by_cases hz : tag s = z
    · subst z
      simp only [tag, hs, dite_true]
    · rw [pure_pmf_of_ne hz, mul_zero] at hx
      exact (lt_irrefl _ hx).elim
  have h := mean_of_agreement d K μ Subtype.val ha
  have he := (posteriorEnergy_eq_iff d K μ Subtype.val h).mpr ha
  refine ⟨tag, h, he, le_antisymm ?_ (posterior_count_le d K μ Subtype.val h he)⟩
  simpa only [Fintype.card_coe] using Finset.card_le_univ (signalLaw d K).support

end MathEconLib.Probability.FinDist
