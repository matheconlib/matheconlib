/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.CoverSubsidy
import Mathlib.Tactic.Linarith

/-!
# Household liquidity and service grants

Each household has a payment cap in addition to its coalition outside options.
Singleton constraints bound receipts only. They cannot replace real projects
when the planner buys service. Prices bound gross grant savings before any
cost of extending credit.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.PortfolioCover

open Finset

variable {J W : Type*} {hits : J → W → Prop} {f : J → ℝ} {a b v u p q : W → ℝ}

/-- Stable payments within household limits. -/
def Affordable (hits : J → W → Prop) (f : J → ℝ) (a v : W → ℝ) : Prop :=
  StablePayments hits f v ∧ ∀ w, v w ≤ a w

variable [Fintype W]

/-- The public budget supplements affordable receipts for a real whole cover. -/
def AffordableGrant (hits : J → W → Prop) (f : J → ℝ) (a : W → ℝ) (B : ℝ) : Prop :=
  ∃ s v, CoversAll univ hits s ∧ Affordable hits f a v ∧ bill f s ≤ (∑ w, v w) + B

/-- Supporting prices for receipts. The comparison includes every alternative
payment schedule, so taking unchanged caps certifies optimal receipts. -/
def LiquidityPrices (hits : J → W → Prop) (f : J → ℝ) (a v p : W → ℝ) : Prop :=
  Affordable hits f a v ∧ (∀ w, 0 ≤ p w ∧ p w ≤ 1) ∧
    ∀ b u, Affordable hits f b u → (∑ w, u w) - (∑ w, v w) ≤ dotProduct (b - a) p

private def rows (hits : J → W → Prop) : J ⊕ W → W → Prop :=
  Sum.elim hits (fun i w => i = w)

private theorem rows_iff [∀ i w, Decidable (rows hits i w)] :
    Priced (rows hits) (Sum.elim f a) v ↔ Affordable hits f a v := by
  classical
  unfold Affordable
  rw [stable_iff_priced]
  have left (j : J) : (univ.filter (rows hits (.inl j))) = univ.filter (hits j) := by
    ext w
    rw [mem_filter, mem_filter]
    rfl
  have right (i : W) : (univ.filter (rows hits (.inr i))) = {i} := by
    ext w
    rw [mem_filter, mem_singleton, eq_comm (a := w), and_iff_right (mem_univ _)]
    rfl
  simp only [Priced, Sum.forall, left, right, sum_singleton, Sum.elim_inl, Sum.elim_inr,
    and_assoc]

/-- Clip all fractional purchases at one, even for households with zero cap. -/
private theorem clip [Fintype J] {z : J ⊕ W → ℝ} [∀ i w, Decidable (rows hits i w)]
    (hz : Fractional (rows hits) z) :
    Fractional (rows hits) (fun i => min (z i) 1) := by
  classical
  refine ⟨fun i => le_min (hz.1 i) zero_le_one, fun w => ?_⟩
  by_cases h : ∀ i, rows hits i w → z i ≤ 1
  · refine (hz.2 w).trans ?_
    apply sum_le_sum
    intro i hi
    exact le_min le_rfl (h i (mem_filter.mp hi).2)
  · push Not at h
    obtain ⟨i, hi, hlt⟩ := h
    exact (le_min hlt.le le_rfl).trans (single_le_sum
      (f := fun j => min (z j) 1) (fun j _ => le_min (hz.1 j) zero_le_one)
      (mem_filter.mpr ⟨mem_univ i, hi⟩))

/-- Attaining receipts and liquidity prices exist even when some caps vanish. -/
theorem liquidity_exists [Finite J] (hf : ∀ j, 0 ≤ f j) (ha : ∀ w, 0 ≤ a w) :
    ∃ v p, LiquidityPrices hits f a v p := by
  classical
  let _ : Fintype J := Fintype.ofFinite J
  have hc : CoversAll univ (rows hits) univ :=
    fun w _ => ⟨Sum.inr w, mem_univ _, rfl⟩
  have hn : ∀ i, 0 ≤ Sum.elim f a i := Sum.forall.mpr ⟨hf, ha⟩
  obtain ⟨z, v, hz, hv, he⟩ := fractional_strong hn hc
  let y := fun i => min (z i) 1
  have hy : Fractional (rows hits) y := clip hz
  have hle : dotProduct (Sum.elim f a) y ≤ ∑ w, v w := by
    rw [← he]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hn i)
  refine ⟨v, fun w => y (.inr w), rows_iff.mp hv,
    fun w => ⟨hy.1 _, min_le_right _ _⟩, fun b u hu => ?_⟩
  have hub := (rows_iff.mpr hu).le_fractional hy
  rw [sub_dotProduct]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hub hle ⊢
  linarith

theorem LiquidityPrices.maximal (h : LiquidityPrices hits f a v p)
    (hu : Affordable hits f a u) : (∑ w, u w) ≤ ∑ w, v w := by
  simpa using h.2.2 a u hu

/-- A household below its cap has zero liquidity price. -/
theorem LiquidityPrices.slack (h : LiquidityPrices hits f a v p)
    (w : W) (hw : v w < a w) : p w = 0 := by
  have ht := h.2.2 v v ⟨h.1.1, fun _ => le_rfl⟩
  rw [sub_self, dotProduct] at ht
  have hn : ∀ i ∈ univ, (v - a) i * p i ≤ 0 :=
    fun i _ => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h.1.2 i)) (h.2.1 i).1
  have he := (sum_eq_zero_iff_of_nonpos hn).mp (le_antisymm (sum_nonpos hn) ht) w (mem_univ _)
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hw.ne)

/-- For a fixed least whole bill, receipt gains equal grant savings. Endpoint
prices bound finite changes even if the optimal payments change discontinuously. -/
theorem LiquidityPrices.savings (h : LiquidityPrices hits f a v p)
    (h' : LiquidityPrices hits f b u q) (I : ℝ) :
    dotProduct (b - a) q ≤ (I - ∑ w, v w) - (I - ∑ w, u w) ∧
    (I - ∑ w, v w) - (I - ∑ w, u w) ≤ dotProduct (b - a) p := by
  have lo := h'.2.2 a v h.1
  have hi := h.2.2 b u h'.1
  rw [sub_dotProduct] at lo
  simp only [sub_dotProduct] at hi ⊢
  constructor <;> linarith

/-- Additional payment capacity can save at most its face value in grants. -/
theorem LiquidityPrices.relax (h : LiquidityPrices hits f a v p)
    (h' : LiquidityPrices hits f b u q) (hab : ∀ w, a w ≤ b w) :
    0 ≤ (∑ w, u w) - ∑ w, v w ∧
      (∑ w, u w) - (∑ w, v w) ≤ ∑ w, (b w - a w) := by
  refine ⟨sub_nonneg.mpr (h'.maximal ⟨h.1.1, fun w => (h.1.2 w).trans (hab w)⟩),
    (h.2.2 b u h'.1).trans ?_⟩
  exact sum_le_sum fun w _ => mul_le_of_le_one_right (sub_nonneg.mpr (hab w)) (h.2.1 w).2

/-- For an optimal fractional cover, the extra grant vanishes exactly when
some uncapped revenue maximizer respects every cap. -/
theorem LiquidityPrices.no_loss [Fintype J] [∀ j w, Decidable (hits j w)]
    (h : LiquidityPrices hits f a v p) {x : J → ℝ} (hx : Fractional hits x) :
    dotProduct f x - (∑ w, v w) = 0 ↔
      ∃ y, Affordable hits f a y ∧ (∑ w, y w) = dotProduct f x := by
  constructor
  · intro he
    exact ⟨v, h.1, (sub_eq_zero.mp he).symm⟩
  · rintro ⟨y, hy, he⟩
    exact sub_eq_zero.mpr (le_antisymm (he.ge.trans (h.maximal hy))
      ((stable_iff_priced.mp h.1.1).le_fractional hx))

/-- All liquidity prices can be zero exactly when the current receipts
already dominate every stable schedule, including those outside the caps. -/
theorem zero_prices_iff (h : Affordable hits f a v) :
    LiquidityPrices hits f a v 0 ↔
      ∀ y, StablePayments hits f y → (∑ w, y w) ≤ ∑ w, v w := by
  constructor
  · intro hp y hy
    simpa using hp.2.2 y y ⟨hy, fun _ => le_rfl⟩
  · intro hm
    refine ⟨h, fun _ => ⟨le_rfl, zero_le_one⟩, fun _ y hy => ?_⟩
    simpa using hm y hy.1

/-- The smallest grant splits into two nonnegative terms. The first is
the original whole versus fractional gap. The second is lost revenue.
All the witnesses refer to the same system of real projects. -/
theorem grant_decomposition [Fintype J] [∀ j w, Decidable (hits j w)]
    (hf : ∀ j, 0 ≤ f j) (ha : ∀ w, 0 ≤ a w)
    (hall : CoversAll univ hits univ) :
    ∃ s x v p, CoversAll univ hits s ∧ Fractional hits x ∧ LiquidityPrices hits f a v p ∧
      (∀ t, CoversAll univ hits t → bill f s ≤ bill f t) ∧
      (∀ y, Fractional hits y → dotProduct f x ≤ dotProduct f y) ∧
      0 ≤ bill f s - dotProduct f x ∧ 0 ≤ dotProduct f x - (∑ w, v w) ∧
      (∀ B, Fundable hits f B ↔ bill f s - dotProduct f x ≤ B) ∧
      ∀ B, AffordableGrant hits f a B ↔
        (bill f s - dotProduct f x) + (dotProduct f x - ∑ w, v w) ≤ B := by
  classical
  obtain ⟨s, x, _, hs, hx, _, hm, hl, _, hg, hb⟩ := minimum_grant hf hall
  obtain ⟨v, p, hp⟩ := liquidity_exists (hits := hits) hf ha
  refine ⟨s, x, v, p, hs, hx, hp, hm, hl, hg,
    sub_nonneg.mpr ((stable_iff_priced.mp hp.1.1).le_fractional hx), hb, fun B => ?_⟩
  constructor
  · rintro ⟨t, y, ht, hy, he⟩
    linarith [hm t ht, hp.maximal hy]
  · intro he
    exact ⟨s, v, hs, hp.1, by linarith⟩

end MathEconLib.Examples.PortfolioCover
