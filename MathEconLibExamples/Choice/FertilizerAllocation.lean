/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact marginal certificates for divisible farm inputs

The saturating response is the elementary rectangular hyperbola used in
AgriLib.Yield.saturatingFertilizerYield (Svyable/AgriLib at
a59d521eb3cd43d3bcb83399ee1758bb0ac3078b, Yield.lean, 0BSD).
Here its potential is measured in supplied monetary benefit units. We prove
a separate exact loss identity and use MEL's native utility maximizers.
No dependency on AgriLib or its verification, no empirically calibrated yield
or fertilizer recommendation, no claim that multipliers exist at every optimum.
The finite budget and box constraints model divisible inputs, not discrete lots.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.FertilizerAllocation

open MathEconLib MathEconLib.Preferences
open scoped BigOperators

/-- Benefit with fixed positive half-saturation scale. -/
def benefit (p k x : ℝ) : ℝ := p * x / (k + x)

/-- Marginal value at the incumbent input. -/
def marginal (p k x : ℝ) : ℝ := p * k / (k + x)^2

/-- Exact tangent remainder, not a constant quadratic approximation. -/
def curvature (p k x y : ℝ) : ℝ :=
  p * k * (y - x)^2 / ((k + x)^2 * (k + y))

/-- The marginal tangent overestimates benefit by precisely this remainder. -/
theorem benefit_gap (p k x y : ℝ) (hk : 0 < k) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    benefit p k x - benefit p k y =
      -marginal p k x * (y - x) + curvature p k x y := by
  have h₁ : k + x ≠ 0 := by linarith
  have h₂ : k + y ≠ 0 := by linarith
  unfold benefit marginal curvature
  field_simp [h₁, h₂]
  ring

theorem curvature_nonneg (p k x y : ℝ) (hp : 0 ≤ p) (hk : 0 < k)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ curvature p k x y := by
  have ha : 0 ≤ k + x := by linarith
  have hb : 0 ≤ k + y := by linarith
  exact div_nonneg (mul_nonneg (mul_nonneg hp hk.le) (sq_nonneg _))
    (mul_nonneg (pow_nonneg ha 2) hb)

theorem curvature_pos (p k x y : ℝ) (hp : 0 < p) (hk : 0 < k)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hne : x ≠ y) : 0 < curvature p k x y := by
  have ha : 0 < k + x := by linarith
  have hb : 0 < k + y := by linarith
  have hc : 0 < (y - x)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)
  exact div_pos (mul_pos (mul_pos hp hk) hc) (mul_pos (pow_pos ha 2) hb)

variable {I : Type*} [Fintype I]

/-- Aggregate benefit under an allocation. -/
def value (p k x : I → ℝ) : ℝ := ∑ i, benefit (p i) (k i) (x i)

/-- Linear expense, with all fields priced in the same currency. -/
def spend (c x : I → ℝ) : ℝ := ∑ i, c i * x i

/-- Feasible field doses and one budget. -/
def Feasible (c u : I → ℝ) (B : ℝ) (x : I → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ u i) ∧ spend c x ≤ B

/-- A nonnegative budget rent and fieldwise marginal inequalities on the
whole local feasible interval. At lower and upper active bounds these are
one-sided, not equality requirements. -/
def Priced (p k c u : I → ℝ) (B : ℝ) (x : I → ℝ) (price : ℝ) : Prop :=
  0 ≤ price ∧ price * (B - spend c x) = 0 ∧
    ∀ i t, 0 ≤ t → t ≤ u i →
      (marginal (p i) (k i) (x i) - price * c i) * (t - x i) ≤ 0

/-- The local certificate reduces to two active-bound margin tests.
When the cap is zero neither directional test is required. -/
theorem local_margin_iff {m x u : ℝ} (hx : 0 ≤ x) (hu : x ≤ u) :
    (∀ t, 0 ≤ t → t ≤ u → m * (t - x) ≤ 0) ↔
      (0 < x → 0 ≤ m) ∧ (x < u → m ≤ 0) := by
  constructor
  · intro h
    constructor
    · intro hp
      by_contra! hm
      have hbad : 0 < m * (0 - x) := mul_pos_of_neg_of_neg hm (by linarith)
      exact (not_lt_of_ge (h 0 le_rfl (hx.trans hu))) hbad
    · intro hp
      by_contra! hm
      have hbad : 0 < m * (u - x) := mul_pos hm (by linarith)
      exact (not_lt_of_ge (h u (hx.trans hu) le_rfl)) hbad
  · rintro ⟨hl, hh⟩ t ht ht'
    rcases lt_trichotomy t x with hlt | he | hgt
    · exact mul_nonpos_of_nonneg_of_nonpos (hl (ht.trans_lt hlt)) (sub_nonpos.mpr hlt.le)
    · simp [he]
    · exact mul_nonpos_of_nonpos_of_nonneg (hh (hgt.trans_le ht')) (sub_nonneg.mpr hgt.le)

/-- The two scalar boundary tests on each field certify its local price. -/
theorem priced_of_margins (p k c u : I → ℝ) (B : ℝ) (x : I → ℝ) (price : ℝ)
    (hx : Feasible c u B x) (hprice : 0 ≤ price) (hslack : price * (B - spend c x) = 0)
    (hl : ∀ i, 0 < x i → price * c i ≤ marginal (p i) (k i) (x i))
    (hu : ∀ i, x i < u i → marginal (p i) (k i) (x i) ≤ price * c i) :
    Priced p k c u B x price :=
  ⟨hprice, hslack, fun i => (local_margin_iff (hx.1 i).1 (hx.1 i).2).mpr
    ⟨fun hi => sub_nonneg.mpr (hl i hi), fun hi => sub_nonpos.mpr (hu i hi)⟩⟩

/-- Exact price accounting for every competing feasible dose vector:
budget slack, priced local displacement and nonlinear curvature. -/
theorem price_gap (p k c x y : I → ℝ) (price : ℝ)
    (hk : ∀ i, 0 < k i) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    value p k x - value p k y =
      price * (spend c x - spend c y) +
      (∑ i, (price * c i - marginal (p i) (k i) (x i)) * (y i - x i)) +
      ∑ i, curvature (p i) (k i) (x i) (y i) := by
  have hsum : (∑ i, (benefit (p i) (k i) (x i) - benefit (p i) (k i) (y i))) =
      ∑ i, (price * (c i * x i - c i * y i) +
        (price * c i - marginal (p i) (k i) (x i)) * (y i - x i) +
        curvature (p i) (k i) (x i) (y i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [benefit_gap _ _ _ _ (hk i) (hx i) (hy i)]
    ring
  unfold value spend
  rw [← Finset.sum_sub_distrib, hsum]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]

/-- A certificate prices the loss of every feasible competitor at no less
than its exact sum of curvature remainders. -/
theorem regret_lower (p k c u : I → ℝ) (B : ℝ) (x y : I → ℝ) (price : ℝ)
    (hk : ∀ i, 0 < k i) (hx : Feasible c u B x) (hy : Feasible c u B y)
    (h : Priced p k c u B x price) :
    (∑ i, curvature (p i) (k i) (x i) (y i)) ≤ value p k x - value p k y := by
  rw [price_gap p k c x y price hk (fun i => (hx.1 i).1) (fun i => (hy.1 i).1)]
  have hb : 0 ≤ price * (spend c x - spend c y) := by
    have hh := mul_nonneg h.1 (sub_nonneg.mpr hy.2)
    nlinarith only [hh, h.2.1]
  have hs : 0 ≤ ∑ i, (price * c i - marginal (p i) (k i) (x i)) * (y i - x i) :=
    Finset.sum_nonneg fun i _ => by
      have hi := h.2.2 i (y i) (hy.1 i).1 (hy.1 i).2
      nlinarith only [hi]
  linarith only [hb, hs]

/-- Direct consumer of MEL's utility-based choice operator: the supplied
priced feasible allocation maximizes benefit on the actual budget set. -/
theorem certified_maximizer (p k c u : I → ℝ) (B : ℝ) (x : I → ℝ) (price : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hk : ∀ i, 0 < k i)
    (hx : Feasible c u B x) (h : Priced p k c u B x price) :
    x ∈ Choice.maximizers (Preference.ofUtility (value p k)) {z | Feasible c u B z} := by
  refine (Choice.mem_maximizers_ofUtility _).2 ⟨hx, ?_⟩
  intro y hy
  have hnon : 0 ≤ ∑ i, curvature (p i) (k i) (x i) (y i) :=
    Finset.sum_nonneg fun i _ => curvature_nonneg _ _ _ _ (hp i) (hk i)
      (hx.1 i).1 (hy.1 i).1
  exact sub_nonneg.mp (hnon.trans (regret_lower p k c u B x y price hk hx hy h))

/-- If every potential benefit is positive, no different feasible competitor
has equal value. This includes optima at box boundaries. -/
theorem certified_unique (p k c u : I → ℝ) (B : ℝ) (x y : I → ℝ) (price : ℝ)
    (hp : ∀ i, 0 < p i) (hk : ∀ i, 0 < k i)
    (hx : Feasible c u B x) (hy : Feasible c u B y)
    (h : Priced p k c u B x price) (he : value p k x ≤ value p k y) :
    x = y := by
  have hb := regret_lower p k c u B x y price hk hx hy h
  funext i
  by_contra hne
  have hp' := curvature_pos _ _ _ _ (hp i) (hk i) (hx.1 i).1 (hy.1 i).1 hne
  have hsingle :
      curvature (p i) (k i) (x i) (y i) ≤ ∑ j, curvature (p j) (k j) (x j) (y j) :=
    Finset.single_le_sum (fun j _ => curvature_nonneg _ _ _ _ (hp j).le (hk j)
      (hx.1 j).1 (hy.1 j).1) (Finset.mem_univ i)
  linarith only [hb, he, hp', hsingle]

end MathEconLibExamples.FertilizerAllocation
