/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.HouseholdLiquidity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Targeting liquidity under a shared assistance budget

A unit of support raises one household's payment limit by one. The planner
chooses support and stable receipts jointly. A weight of zero maximizes
receipts, while one charges the program its full cost. Only assistance uses
the earmarked budget. The residual service grant also counts toward total outlay.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.PortfolioCover.Assistance

open Finset Optimization.FiniteLP

variable {J W : Type*} [Fintype W] {hits : J → W → Prop} {f : J → ℝ}
  {a c z v p : W → ℝ} {K t r : ℝ}

/-- Assistance z and household contributions v at initial limits a. -/
def Plan (hits : J → W → Prop) (f : J → ℝ) (a c : W → ℝ) (K : ℝ) (z v : W → ℝ) : Prop :=
  (∀ w, 0 ≤ z w) ∧ dotProduct c z ≤ K ∧ Affordable hits f (a + z) v

/-- Receipts less the specified weight on program costs. -/
def score (c : W → ℝ) (t : ℝ) (z v : W → ℝ) : ℝ :=
  (∑ w, v w) - t * dotProduct c z

/-- Prices support the joint optimum against changes in both household limits
and the shared budget. Only final limits constrain payments. -/
def SupportsPlan (hits : J → W → Prop) (f : J → ℝ) (a c : W → ℝ) (K t : ℝ)
    (z v p : W → ℝ) (r : ℝ) : Prop :=
  Plan hits f a c K z v ∧ (∀ w, 0 ≤ p w) ∧ 0 ≤ r ∧
    ∀ b L y u, Plan hits f b c L y u →
      score c t y u ≤ score c t z v + dotProduct (b - a) p + (L - K) * r

private def limits (f : J → ℝ) (a : W → ℝ) (K : ℝ) : J ⊕ W ⊕ Unit → ℝ :=
  Sum.elim f (Sum.elim a (fun _ => K))

private def objective (c : W → ℝ) (t : ℝ) : W ⊕ W → ℝ :=
  Sum.elim (fun _ => 1) (fun w => -(t * c w))

private theorem objective_eq (x : W ⊕ W → ℝ) :
    dotProduct (objective c t) x = score c t (x ∘ Sum.inr) (x ∘ Sum.inl) := by
  simp [objective, score, dotProduct, Fintype.sum_sum_type, mul_assoc, mul_sum, sub_eq_add_neg]

private def technology (hits : J → W → Prop) (c : W → ℝ) :
    Matrix (J ⊕ W ⊕ Unit) (W ⊕ W) ℝ := by
  classical
  exact Matrix.of (Sum.elim
    (fun j => Sum.elim (fun w => if hits j w then 1 else 0) (fun _ => 0))
    (Sum.elim (fun i => Sum.elim (fun w => if i = w then 1 else 0)
      (fun w => if i = w then -1 else 0)) (fun _ => Sum.elim (fun _ => 0) c)))

private theorem feasible_iff (x : W ⊕ W → ℝ) :
    Feasible (technology hits c) (limits f a K) x ↔
      Plan hits f a c K (x ∘ Sum.inr) (x ∘ Sum.inl) := by
  classical
  unfold Plan Affordable
  rw [stable_iff_priced]
  simp [Feasible, technology, limits, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Sum.forall, ite_mul, Priced, sum_filter, ← sub_eq_add_neg]
  tauto

theorem SupportsPlan.optimal (h : SupportsPlan hits f a c K t z v p r)
    {y u : W → ℝ} (hy : Plan hits f a c K y u) : score c t y u ≤ score c t z v := by
  simpa using h.2.2.2 a K y u hy

/-- Existence does not require positive unit costs or a bounded support set. -/
theorem exists_support [Fintype J] (hf : ∀ j, 0 ≤ f j) (ha : ∀ w, 0 ≤ a w)
    (hc : ∀ w, 0 ≤ c w) (hk : 0 ≤ K) (ht : 0 ≤ t) (hall : CoversAll univ hits univ) :
    ∃ z v p r, SupportsPlan hits f a c K t z v p r := by
  have zero : Feasible (technology hits c) (limits f a K) 0 := by
    apply (feasible_iff _).mpr
    refine ⟨fun _ => le_rfl, by simpa using hk, ⟨fun _ => le_rfl, fun U s _ => ?_⟩, ?_⟩
    · simp only [Function.comp_apply, Pi.zero_apply, sum_const_zero]
      exact sum_nonneg fun j _ => hf j
    · simpa using ha
  have bound : ∀ x, Feasible (technology hits c) (limits f a K) x →
      dotProduct (objective c t) x ≤ bill f univ := by
    intro x hx
    have h := (feasible_iff x).mp hx
    rw [objective_eq]
    exact (sub_le_self _ (mul_nonneg ht (sum_nonneg fun w _ =>
      mul_nonneg (hc w) (h.1 w)))).trans (h.2.2.1.2 _ _ hall)
  obtain ⟨x, d, hx, hd, he⟩ := strong zero ⟨_, bound⟩
  refine ⟨_, _, fun w => d (.inr (.inl w)), d (.inr (.inr ())),
    (feasible_iff x).mp hx, fun w => hd.1 _, hd.1 _, fun b L y u hy => ?_⟩
  have hw := weak ((feasible_iff (Sum.elim u y)).mpr
    (show Plan hits f b c L y u from hy)) hd
  rw [objective_eq] at he hw
  rw [sub_dotProduct]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr] at hw
  simp only [dotProduct, limits, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_unique] at he hw ⊢
  linarith

/-- A positive budget price requires exhaustion. -/
theorem SupportsPlan.budget (h : SupportsPlan hits f a c K t z v p r) :
    (K - dotProduct c z) * r = 0 := by
  have hb := h.2.2.2 a (dotProduct c z) z v ⟨h.1.1, le_rfl, h.1.2.2⟩
  simp only [sub_self, zero_dotProduct, add_zero] at hb
  exact le_antisymm (by linarith) (mul_nonneg (sub_nonneg.mpr h.1.2.1) h.2.2.1)

private theorem exchange (h : SupportsPlan hits f a c K t z v p r)
    (d : W → ℝ) (hd : ∀ w, 0 ≤ (z + d) w) :
    dotProduct d p ≤ (t + r) * dotProduct c d := by
  have hh : Plan hits f (a - d) c (dotProduct c (z + d)) (z + d) v := by
    refine ⟨hd, le_rfl, ?_⟩
    rw [show a - d + (z + d) = a + z by abel]
    exact h.1.2.2
  have hh' := h.2.2.2 _ _ _ _ hh
  rw [show a - d - a = -d by abel, neg_dotProduct, dotProduct_add] at hh'
  unfold score at hh'
  rw [dotProduct_add] at hh'
  linarith [h.budget]

/-- Targeting rule. With gross receipts (t = 0) the hurdle reflects scarcity
alone. Net receipts (t = 1) also charge each unit its direct cost. -/
theorem SupportsPlan.target (h : SupportsPlan hits f a c K t z v p r) (w : W) :
    p w ≤ (t + r) * c w ∧ (0 < z w → p w = (t + r) * c w) := by
  classical
  have hu := exchange h (Pi.single w 1) (fun i =>
    add_nonneg (h.1.1 i) (by simp [Pi.single_apply]; split <;> simp))
  have hu' : p w ≤ (t + r) * c w := by
    simpa [dotProduct, Pi.single_apply, ite_mul, mul_ite] using hu
  refine ⟨hu', fun hw => le_antisymm hu' ?_⟩
  have hl := exchange h (Pi.single w (-z w)) (by
    intro i
    by_cases hi : i = w
    · simp [hi]
    · simpa [Pi.single_eq_of_ne hi] using h.1.1 i)
  simp [dotProduct, Pi.single_apply, ite_mul, mul_ite] at hl
  apply le_of_mul_le_mul_left _ hw
  linarith

/-- A sufficient test using the supporting prices of the final household
limits. This requires no prediction of prices from the initial limits. -/
theorem optimal_of_prices (hz : ∀ w, 0 ≤ z w) (hp : LiquidityPrices hits f (a + z) v p)
    (hr : 0 ≤ r) (hb : dotProduct c z ≤ K) (htight : (K - dotProduct c z) * r = 0)
    (ht : ∀ w, p w ≤ (t + r) * c w ∧ (0 < z w → p w = (t + r) * c w)) :
    Plan hits f a c K z v ∧
      ∀ y u, Plan hits f a c K y u → score c t y u ≤ score c t z v := by
  refine ⟨⟨hz, hb, hp.1⟩, fun y u hy => ?_⟩
  have h := hp.2.2 _ _ hy.2.2
  rw [add_sub_add_left_eq_sub, sub_dotProduct] at h
  have he : dotProduct z p = (t + r) * dotProduct c z := by
    unfold dotProduct
    rw [mul_sum]
    apply sum_congr rfl
    intro w _
    rcases (hz w).eq_or_lt with hw | hw
    · simp [← hw]
    · rw [(ht w).2 hw, mul_comm (z w), mul_assoc]
  have hl : dotProduct y p ≤ (t + r) * dotProduct c y := by
    unfold dotProduct
    rw [mul_sum]
    apply sum_le_sum
    intro w _
    rw [mul_comm (y w), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ht w).1 (hy.1 w)
  unfold score
  linarith [mul_le_mul_of_nonneg_right hy.2.1 hr]

/-- The least combined public outlay under a shared assistance cap. The
residual grant and program cost are both paid. Projects remain indivisible. -/
theorem minimum_outlay [Fintype J] (hf : ∀ j, 0 ≤ f j) (ha : ∀ w, 0 ≤ a w)
    (hc : ∀ w, 0 ≤ c w) (hk : 0 ≤ K) (hall : CoversAll univ hits univ) :
    ∃ s z v p r, CoversAll univ hits s ∧ SupportsPlan hits f a c K 1 z v p r ∧
      0 ≤ bill f s - (∑ w, v w) ∧
      ∀ B, (∃ y, (∀ w, 0 ≤ y w) ∧ dotProduct c y ≤ K ∧
        AffordableGrant hits f (a + y) (B - dotProduct c y)) ↔
        bill f s - (∑ w, v w) + dotProduct c z ≤ B := by
  classical
  obtain ⟨s, _, _, hs, _, _, hm, _⟩ := minimum_grant hf hall
  obtain ⟨z, v, p, r, h⟩ := exists_support hf ha hc hk zero_le_one hall
  refine ⟨s, z, v, p, r, hs, h, sub_nonneg.mpr (h.1.2.2.1.2 _ _ hs), fun B => ?_⟩
  constructor
  · rintro ⟨y, hy, hb, u, w, hu, hw, he⟩
    have ho := h.optimal (y := y) (u := w) ⟨hy, hb, hw⟩
    unfold score at ho
    linarith [hm u hu]
  · intro he
    exact ⟨z, h.1.1, h.1.2.1, s, v, hs, h.1.2.2, by linarith⟩

/-- Without earmarking, the full unassisted bill is a sufficient assistance
cap. Spending more on support alone cannot improve on zero assistance. -/
theorem unrestricted [Fintype J] (hf : ∀ j, 0 ≤ f j) (ha : ∀ w, 0 ≤ a w)
    (hc : ∀ w, 0 ≤ c w) (hall : CoversAll univ hits univ) :
    ∃ z G, (∀ w, 0 ≤ z w) ∧ dotProduct c z ≤ bill f univ ∧
      AffordableGrant hits f (a + z) G ∧
      ∀ y H, (∀ w, 0 ≤ y w) → AffordableGrant hits f (a + y) H →
        G + dotProduct c z ≤ H + dotProduct c y := by
  have hi : 0 ≤ bill f univ := sum_nonneg fun j _ => hf j
  obtain ⟨s, z, v, _, _, hs, h, _, hb⟩ := minimum_outlay hf ha hc hi hall
  refine ⟨z, bill f s - ∑ w, v w, h.1.1, h.1.2.1,
    ⟨s, v, hs, h.1.2.2, by linarith⟩, fun y H hy hH => ?_⟩
  by_cases he : dotProduct c y ≤ bill f univ
  · exact (hb _).mp ⟨y, hy, he, by simpa using hH⟩
  · obtain ⟨u, w, hu, hw, hh⟩ := hH
    have hn : 0 ≤ H := by linarith [hw.1.2 _ _ hu]
    apply le_trans _ (show bill f univ ≤ H + dotProduct c y by linarith)
    apply (hb _).mp
    refine ⟨0, fun _ => le_rfl, by simpa using hi, univ, 0, hall,
      ⟨⟨fun _ => le_rfl, fun U t _ => ?_⟩, by simpa using ha⟩, by simp⟩
    simp only [Pi.zero_apply, sum_const_zero]
    exact sum_nonneg fun j _ => hf j

end MathEconLib.Examples.PortfolioCover.Assistance
