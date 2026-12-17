/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.ForMathlib.MeasureTheory.EquivalentMartingale
public import Mathlib.Probability.Distributions.Geometric

import MathEconLib.ForMathlib.MeasureTheory.MartingaleRepresentation
import Mathlib.Tactic.NormNum

/-!
# A countable market with infinite first moment

There is a deterministic numéraire and one discounted risky asset. Its initial price is one.
At date one a geometric draw `n` with parameter one half is revealed. The asset becomes
worth zero if `n = 0` and `1 + 2^n` otherwise. Every singleton has positive mass.

Each possible absolute gain contributes exactly one half to the first moment, so the price
is not integrable under the initial law. Still, the only position with nonnegative gains in
both the first two states is zero. Dalang–Morton–Willinger yields an equivalent martingale
law with bounded density. Revealing the draw before the position is chosen removes that
possibility.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MathEconLib.Examples.GeometricMarket

/-- The probability of stopping at each trial, conditional on reaching it. -/
noncomputable def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

private theorem half_ne_zero : half ≠ 0 := by
  intro h
  have he : (1 / 2 : ℝ) = 0 := congrArg Subtype.val h
  norm_num at he

private theorem half_ne_one : half ≠ 1 := by
  intro h
  have he : (1 / 2 : ℝ) = 1 := congrArg Subtype.val h
  norm_num at he

/-- The reference probability of state `n` is `(1 / 2) ^ (n + 1)`. -/
noncomputable def law : Measure ℕ := geometricMeasure half

instance : IsProbabilityMeasure law := isProbabilityMeasure_geometricMeasure

theorem law_singleton_ne_zero (n : ℕ) : law {n} ≠ 0 := by
  rw [law, geometricMeasure_singleton half_ne_zero]
  exact (ENNReal.ofReal_pos.mpr (geometricMeasure_pos half_ne_zero half_ne_one n)).ne'

/-- One share's discounted gain from the first trading period. -/
noncomputable def payoff (n : ℕ) : ℝ := if n = 0 then -1 else 2 ^ n

/-- Prices are frozen after the first period. -/
noncomputable def price (t n : ℕ) : ℝ := if t = 0 then 1 else 1 + payoff n

/-- Nothing is observed before the first trade. The draw is public thereafter. -/
def information : Filtration ℕ (inferInstance : MeasurableSpace ℕ) where
  seq t := if t = 0 then ⊥ else inferInstance
  mono' := by
    intro s t h
    by_cases hs : s = 0
    · simp [hs]
    · have ht : t ≠ 0 := by omega
      simp [hs, ht]
  le' t := by split <;> simp

private theorem measurableNat (f : ℕ → ℝ) : StronglyMeasurable f :=
  (measurable_of_countable _).stronglyMeasurable

theorem adapted (t : ℕ) (_ht : t ≤ 1) :
    StronglyMeasurable[information t] (price t) := by
  cases t with
  | zero => exact stronglyMeasurable_const
  | succ t => exact measurableNat _

/-- The gain is not integrable, since each term of the series of absolute gains is `1/2`. -/
theorem not_integrable_payoff : ¬Integrable payoff law := by
  have he : (fun n : ℕ ↦ (1 - (half : ℝ)) ^ n * (half : ℝ) * ‖payoff n‖) =
      fun _ ↦ (1 / 2 : ℝ) := by
    funext n
    have hn : ‖payoff n‖ = (2 : ℝ) ^ n := by
      by_cases hz : n = 0
      · simp [hz, payoff]
      · simp [payoff, hz]
    rw [hn]
    change (1 - 1 / 2 : ℝ) ^ n * (1 / 2) * 2 ^ n = 1 / 2
    rw [mul_right_comm, ← mul_pow]
    norm_num
  rw [law, integrable_geometricMeasure_iff half_ne_zero, he, summable_const_iff]
  norm_num

theorem not_integrable_price : ¬Integrable (price 1) law := by
  intro h
  apply not_integrable_payoff
  simpa [price, Pi.sub_def, add_comm] using h.sub (integrable_const (1 : ℝ))

/-- Only a zero position can earn a nonnegative gain in both states zero and one. -/
theorem position_eq_zero (θ : ℕ → ℝ) (hm : StronglyMeasurable[information 0] θ)
    (hn : 0 ≤ᵐ[law] (fun n ↦ θ n * payoff n)) : θ = 0 := by
  obtain ⟨c, rfl⟩ := stronglyMeasurable_bot_iff.mp
    (show StronglyMeasurable[⊥] θ from hm)
  have hn' (n : ℕ) : 0 ≤ c * payoff n := ae_iff_of_countable.mp hn n (law_singleton_ne_zero n)
  have h₀ := hn' 0
  have h₁ := hn' 1
  norm_num [payoff] at h₀ h₁
  exact funext fun _ ↦ (show c = 0 by linarith)

/-- There is an equivalent martingale law with bounded density even in this market with
infinite first moment under the initial probability. -/
theorem exists_pricing_law :
    ∃ Q : Measure ℕ, IsProbabilityMeasure Q ∧ Q ≪ law ∧ law ≪ Q ∧
      Martingale (fun t ↦ price (min t 1)) information Q ∧
      ∃ C : ENNReal, C ≠ ⊤ ∧ Q ≤ C • law := by
  apply exists_equivalent_martingale_le_smul adapted
  intro h hh _ hn
  have hz : h 0 = 0 := position_eq_zero _ (hh 0 zero_lt_one) (by
    simpa [Real.inner_apply, price, mul_comm] using hn)
  exact ae_of_all _ fun n ↦ by simp [hz]

/-- This market admits distinct equivalent martingale laws. Uniqueness with one risk and
one period would allow at most two support points, but every state has positive mass. -/
theorem exists_distinct_pricing_laws :
    ∃ Q₁ Q₂ : Measure ℕ,
      (IsProbabilityMeasure Q₁ ∧ Q₁ ≪ law ∧ law ≪ Q₁ ∧
        Martingale (fun t ↦ price (min t 1)) information Q₁) ∧
      (IsProbabilityMeasure Q₂ ∧ Q₂ ≪ law ∧ law ≪ Q₂ ∧
        Martingale (fun t ↦ price (min t 1)) information Q₂) ∧
      Q₁ ≠ Q₂ := by
  let prices (Q : Measure ℕ) : Prop :=
    IsProbabilityMeasure Q ∧ Q ≪ law ∧ law ≪ Q ∧
      Martingale (fun t ↦ price (min t 1)) information Q
  change ∃ Q₁ Q₂, prices Q₁ ∧ prices Q₂ ∧ Q₁ ≠ Q₂
  obtain ⟨Q, hprob, hQP, hPQ, hM, _⟩ := exists_pricing_law
  have hQ : prices Q := ⟨hprob, hQP, hPQ, hM⟩
  by_contra! h
  have hUnique : ∃! R, prices R := ⟨Q, hQ, fun R hR ↦ h R Q hR hQ⟩
  have hcard : law.support.encard ≤ (2 : ℕ) := by
    have hbound := encard_support_map_le_of_existsUnique_equivalent_martingale
      (P := law) (S := price) (T := 1) (𝓕 := information) hUnique measurable_id
    rwa [Measure.map_id, Module.finrank_self] at hbound
  have hsupport : law.support = Set.univ :=
    Set.eq_univ_of_forall fun n ↦ (Measure.mem_support_iff_forall n).2 fun U hU ↦
      (pos_iff_ne_zero.mpr (law_singleton_ne_zero n)).trans_le
        (measure_mono (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
  rw [hsupport] at hcard
  exact Set.infinite_univ (Set.finite_of_encard_le_coe hcard)

/-- With full information at the first trade, the investor can choose the sign and size of
the position and earn a positive gain in every state. -/
theorem no_pricing_law_with_lookahead :
    ¬∃ Q : Measure ℕ, IsProbabilityMeasure Q ∧ Q ≪ law ∧ law ≪ Q ∧
      Martingale (fun t ↦ price (min t 1)) (⊤ : Filtration ℕ _) Q := by
  have hS : ∀ t ≤ 1, StronglyMeasurable[(⊤ : Filtration ℕ _) t] (price t) :=
    fun t _ ↦ measurableNat _
  rw [exists_equivalent_martingale_iff hS]
  intro h
  let z (_ n : ℕ) := payoff n
  have hh := h z (fun _ _ ↦ measurableNat _)
    (ae_of_all _ fun n ↦ by simpa [Real.inner_apply, price, z] using mul_self_nonneg (payoff n))
  have he := ae_iff_of_countable.mp hh 0 (law_singleton_ne_zero 0)
  norm_num [Real.inner_apply, price, z, payoff] at he

end MathEconLib.Examples.GeometricMarket
