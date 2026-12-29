/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLibExamples.SingleParameter.ConservativeBidding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three bids and two rounds are necessary for conservative separation

For the bid alphabet `{0, b}` with `b ≥ 0`, a conservative bidding rule can generate a positive
payment only when the buyer's value is at least `b`. A sale at the posted price `b` then collects
at least as much. This yields a revenue bound for every deterministic reserve path with a common
marginal value distribution, including the degenerate one-bid case `b = 0`. When the set of
allowed posted prices includes `b`, its optimal revenue also bounds average payment.

In one round with a deterministic reserve, the rule played is itself an admissible fixed
comparator. The best fixed gain is therefore nonnegative whenever it exists.

These lower bounds accompany the three-bid, two-round construction in
`ConservativeBidding.exists_conservative_separation`. They formalize the conservative part of
Theorem 7 in Yuanhongde Wang (2026), *Exact Horizon-Free Myerson Revenue Caps and Regret
Separations in Strategically Robust Bidding*, [preprint](https://doi.org/10.5281/zenodo.24940178).
-/

noncomputable section

open scoped BigOperators
open MathEconLib MeasureTheory Set

namespace MathEconLibExamples.SingleParameter.ConservativeBiddingMinimality

private theorem integrable_of_payment_bounds (D : ValueDistribution) {p : ℝ → ℝ} {b : ℝ}
    (hp : Measurable p) (hbounds : ∀ v, 0 ≤ p v ∧ p v ≤ b) :
    Integrable p (D : Measure ℝ) := by
  apply (integrable_const b).mono' hp.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun v ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hbounds v).1]
    exact (hbounds v).2

/-- A conservative bidder using `0` or `b` in a first-price round generates no more revenue
than posting price `b`. The payment rule charges the bid on meeting the reserve and zero
otherwise. Values equal to `b` are included in posted-price demand. -/
public theorem expectedPayment_binary_le_postedPrice
    (D : ValueDistribution) (P : SingleParameterProblem (Fin 2)) {b r : ℝ}
    (hb : 0 ≤ b) (hs : Measurable P.strategy)
    (hpayment : ∀ i, P.payment i =
      if r ≤ (if i = 0 then 0 else b) then (if i = 0 then 0 else b) else 0)
    (hbid : ∀ᵐ v ∂(D : Measure ℝ), (if P.strategy v = 0 then 0 else b) ≤ v) :
    D.expectedPayment P ≤ b * D.probAtLeast b := by
  let posted : ℝ → ℝ := fun v ↦ if b ≤ v then b else 0
  have hposted (v : ℝ) : (0 : ℝ) ≤ posted v ∧ posted v ≤ b := by
    unfold posted
    split_ifs
    · exact ⟨hb, le_rfl⟩
    · exact ⟨le_rfl, hb⟩
  have hi : Integrable (fun v ↦ P.payment (P.strategy v)) (D : Measure ℝ) := by
    apply integrable_of_payment_bounds D (b := b) ((measurable_of_finite P.payment).comp hs)
    intro v
    simp only [Function.comp_apply, hpayment]
    by_cases hzero : P.strategy v = 0
    · simp [hzero, hb]
    · by_cases hr : r ≤ b <;> simp [hzero, hr, hb]
  have hp : Integrable posted (D : Measure ℝ) :=
    integrable_of_payment_bounds D
      (Measurable.ite measurableSet_Ici measurable_const measurable_const) hposted
  have hle : ∀ᵐ v ∂(D : Measure ℝ), P.payment (P.strategy v) ≤ posted v := by
    filter_upwards [hbid] with v hv
    rw [hpayment]
    by_cases hzero : P.strategy v = 0
    · simpa only [hzero, ite_true, ite_self] using (hposted v).1
    · simp only [hzero, ite_false] at hv ⊢
      rw [show posted v = b from ite_eq_left hv]
      split_ifs <;> first | exact le_rfl | exact hb
  rw [← D.expectedPayment_postedPriceProblem P.lowestType P.highestType b]
  calc
    _ ≤ ∫ v, posted v ∂(D : Measure ℝ) := integral_mono_ae hi hp hle
    _ = _ := by
      unfold ValueDistribution.expectedPayment
      congr 1
      funext v
      by_cases hv : b ≤ v <;>
        simp [posted, SingleParameterProblem.postedPriceProblem,
          SingleParameterProblem.PurchaseDecision.payment, hv]

/-- On a finite deterministic reserve path, the seller's cumulative payment from a conservative
binary bidder is at most the number of rounds times the revenue from posting `b`. -/
public theorem sum_expectedPayment_binary_le_postedPrice
    (D : ValueDistribution) {n : ℕ} (P : Fin n → SingleParameterProblem (Fin 2))
    {b : ℝ} (r : Fin n → ℝ) (hb : 0 ≤ b)
    (hs : ∀ t, Measurable (P t).strategy)
    (hpayment : ∀ t i, (P t).payment i =
      if r t ≤ (if i = 0 then 0 else b) then (if i = 0 then 0 else b) else 0)
    (hbid : ∀ t, ∀ᵐ v ∂(D : Measure ℝ), (if (P t).strategy v = 0 then 0 else b) ≤ v) :
    (∑ t, D.expectedPayment (P t)) ≤ (n : ℝ) * (b * D.probAtLeast b) := by
  calc
    _ ≤ ∑ _t : Fin n, b * D.probAtLeast b := Finset.sum_le_sum fun t _ ↦
      expectedPayment_binary_le_postedPrice D (P t) hb (hs t) (hpayment t) (hbid t)
    _ = _ := by simp [nsmul_eq_mul]

/-- In one deterministic round, every upper bound on the utility gain of an admissible fixed
rule is nonnegative. The measurability and integrability of the played rule make it an
admissible comparator with well-defined expected utility and gain zero. -/
public theorem oneRound_fixedGain_nonneg {Action : Type*} [MeasurableSpace Action]
    (D : ValueDistribution) (P : SingleParameterProblem Action)
    (hs : Measurable P.strategy) (hu : Integrable P.U (D : Measure ℝ)) {upper : ℝ}
    (hupper : ∀ s, Measurable s → Integrable (P.withStrategy s).U (D : Measure ℝ) →
      (∫ v, (P.withStrategy s).U v ∂(D : Measure ℝ)) -
        (∫ v, P.U v ∂(D : Measure ℝ)) ≤ upper) :
    0 ≤ upper := by
  simpa only [P.withStrategy_self, sub_self] using
    hupper P.strategy hs (by simpa only [P.withStrategy_self] using hu)

-- The companion three-bid example attains both strict inequalities.
example :
    let D := ValueDistribution.uniformInterval 0 1 zero_lt_one
    let utility := fun P Q : SingleParameterProblem (Fin 3) ↦
      ((∫ v, P.U v ∂(D : Measure ℝ)) + ∫ v, Q.U v ∂(D : Measure ℝ)) / 2
    ∃ (P Q : SingleParameterProblem (Fin 3)) (regret : ℝ),
      IsGreatest ((fun s ↦ utility (P.withStrategy s) (Q.withStrategy s) - utility P Q) ''
        {s | Measurable s}) regret ∧ regret < 0 ∧
      ∀ p ∈ Icc (0 : ℝ) 1, D.sellerProfit
        (SingleParameterProblem.postedPriceProblem 0 1 p) 0 0 <
          (D.expectedPayment P + D.expectedPayment Q) / 2 := by
  dsimp only
  obtain ⟨P, Q, _, _, _, hregret, hposted, hpayment⟩ :=
    ConservativeBidding.exists_conservative_separation
  refine ⟨P, Q, -(1 / 192), hregret, by norm_num, ?_⟩
  intro p hp
  have hp_le := hposted.2 ⟨p, hp, rfl⟩
  linarith

end MathEconLibExamples.SingleParameter.ConservativeBiddingMinimality
