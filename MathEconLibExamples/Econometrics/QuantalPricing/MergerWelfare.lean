/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.QuantalPricing.Response
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# How changes in pricing probabilities affect consumers

For any two laws on one finite menu, pair each change in relative probability
with the difference in consumer surplus. This gives the exact gain from
better optimization and the amount it must cover to offset common ownership.
The benchmark can come from a different game, including a selected equilibrium.
-/

@[expose] public section
noncomputable section
namespace MathEconLib.Examples.Econometrics.QuantalPricing.Merger

variable {A : Type*} [Fintype A]

/-- Average payoff, with a separate law over price portfolios. -/
def average (p W : A → ℝ) : ℝ := ∑ a, p a * W a

/-- Each unordered comparison is counted twice. No division by a probability is needed. -/
def shift (p q W : A → ℝ) : ℝ :=
  ∑ a, ∑ b, (q a * p b - p a * q b) * (W a - W b)

/-- A general accounting identity for any two pricing rules on the post-merger menu. -/
theorem shift_eq {p q : A → ℝ} (hp : Simplex p) (hq : Simplex q) (W : A → ℝ) :
    shift p q W = 2 * (average q W - average p W) := by
  have term (a b : A) :
      (q a * p b - p a * q b) * (W a - W b) =
      (q a * W a) * p b - q a * (p b * W b) -
        ((p a * W a) * q b - p a * (q b * W b)) := by ring
  simp only [shift, term, Finset.sum_sub_distrib, ← Finset.mul_sum, hp.2, hq.2, mul_one,
    ← Finset.sum_mul, average]
  ring

/-- The gain under common ownership must cover the shortfall relative to
pre-merger consumer surplus B. -/
theorem merger_gain_iff {p q : A → ℝ} (hp : Simplex p) (hq : Simplex q) (W : A → ℝ) (B : ℝ) :
    B < average q W ↔ 2 * (B - average p W) < shift p q W := by
  rw [shift_eq hp hq]
  constructor <;> intro h <;> linarith

variable [Nonempty A]

/-- The post-merger odds tilt toward a portfolio exactly when its scaled profit
contrast increases. Payoff tables may also change. -/
theorem odds_tilt_iff {B : Type*} [Fintype B] [Nonempty B]
    (u : A → ℝ) (v : B → ℝ) (σ τ : ℝ) (a b : A) (x y : B) :
    response σ u a * response τ v y < response τ v x * response σ u b ↔
      (u a - u b) / σ < (v x - v y) / τ := by
  simp only [response, div_mul_div_comm, ← Real.exp_add]
  rw [mul_comm (∑ i, Real.exp (u i / σ)) (∑ i, Real.exp (v i / τ)),
    div_lt_div_iff_of_pos_right (mul_pos (denominator_pos τ v) (denominator_pos σ u)),
    Real.exp_lt_exp, sub_div, sub_div]
  constructor <;> intro h <;> linarith

/-- A sufficient comparison for two logit policies. It only restricts pairs
with different consumer surplus. One pair must change the odds strictly. -/
theorem gain_of_scaled_gaps (u v W : A → ℝ) (σ τ : ℝ)
    (h : ∀ a b, W b < W a → (u a - u b) / σ ≤ (v a - v b) / τ)
    (hs : ∃ a b, W b < W a ∧ (u a - u b) / σ < (v a - v b) / τ) :
    average (response σ u) W < average (response τ v) W := by
  let p := response σ u
  let q := response τ v
  have ord (a b : A) (hw : W b < W a) : p a * q b ≤ q a * p b := by
    by_contra! hn
    have ha := (odds_tilt_iff v u τ σ a b a b).mp hn
    exact (h a b hw).not_gt ha
  have nn (a b : A) : 0 ≤ (q a * p b - p a * q b) * (W a - W b) := by
    rcases lt_trichotomy (W b) (W a) with hw | hw | hw
    · exact mul_nonneg (sub_nonneg.mpr (ord a b hw)) (sub_nonneg.mpr hw.le)
    · rw [hw, sub_self, mul_zero]
    · have hn := ord b a hw
      rw [mul_comm (p b), mul_comm (q b)] at hn
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hn) (sub_nonpos.mpr hw.le)
  have pos : 0 < shift p q W := by
    obtain ⟨a, b, hw, ha⟩ := hs
    apply Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦ nn i j))
    refine ⟨a, Finset.mem_univ _, Finset.sum_pos' (fun j _ ↦ nn _ j) ?_⟩
    exact ⟨b, Finset.mem_univ _, mul_pos
      (sub_pos.mpr ((odds_tilt_iff u v σ τ a b a b).mpr ha)) (sub_pos.mpr hw)⟩
  rw [shift_eq (response_simplex σ u) (response_simplex τ v)] at pos
  linarith

end MathEconLib.Examples.Econometrics.QuantalPricing.Merger
