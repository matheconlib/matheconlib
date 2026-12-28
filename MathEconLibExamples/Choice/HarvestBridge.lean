/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.TargetedLiquidity
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-!
# Bridge finance from planting to harvest

Cash a is available when service payments fall due. Harvest surplus h after
protected consumption repays interest-free loans in full. The public grant
is permanent expenditure, whereas principal consumes temporary lending capacity.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.PortfolioCover.HarvestBridge

open Finset Assistance

variable {J W : Type*} [Fintype W] {hits : J → W → Prop} {f : J → ℝ}
  {a h v z : W → ℝ} {K R : ℝ}

/-- The lender advances z at planting and collects it from harvest surplus. -/
def Loan (hits : J → W → Prop) (f : J → ℝ) (a h : W → ℝ) (K : ℝ)
    (z v : W → ℝ) : Prop :=
  (∀ w, 0 ≤ z w ∧ z w ≤ h w) ∧ (∑ w, z w) ≤ K ∧ Affordable hits f (a + z) v

/-- Borrow only the uncovered portion of a payment. -/
def need (a v : W → ℝ) (w : W) : ℝ := max 0 (v w - a w)

theorem Loan.lifetime (hl : Loan hits f a h K z v) : Affordable hits f (a + h) v :=
  ⟨hl.2.2.1, fun w => (hl.2.2.2 w).trans (add_le_add_right (hl.1 w).2 _)⟩

theorem Loan.least (hl : Loan hits f a h K z v) (w : W) : need a v w ≤ z w :=
  max_le (hl.1 w).1 (by have ht := hl.2.2.2 w; simp only [Pi.add_apply] at ht; linarith)

/-- Exact implementation of a lifetime schedule. -/
theorem borrow (hh : ∀ w, 0 ≤ h w) (hv : Affordable hits f (a + h) v)
    (hk : (∑ w, need a v w) ≤ K) : Loan hits f a h K (need a v) v := by
  refine ⟨fun w => ⟨le_max_left _ _, max_le (hh w) ?_⟩, hk, hv.1, fun w => ?_⟩
  · have ht := hv.2 w
    simp only [Pi.add_apply] at ht
    linarith
  · rw [Pi.add_apply]
    exact sub_le_iff_le_add'.mp (le_max_right _ _)

/-- Minimum principal for any attainable receipt target, optimizing over
payment reallocations. Equality at the threshold is feasible. -/
theorem minimum_bridge (hh : ∀ w, 0 ≤ h w) (hv : Affordable hits f (a + h) v)
    (hr : R ≤ ∑ w, v w) :
    ∃ u, Affordable hits f (a + h) u ∧ R ≤ (∑ w, u w) ∧
      ∀ B, (∃ y w, Loan hits f a h B y w ∧ R ≤ ∑ i, w i) ↔ (∑ i, need a u i) ≤ B := by
  classical
  let S := {u | Affordable hits f (a + h) u ∧ R ≤ ∑ w, u w}
  have closed : IsClosed S := by
    simp only [S, Affordable, stable_iff_priced, Priced, Set.ofPred_and, Set.ofPred_forall]
    repeat' first | apply IsClosed.inter | apply isClosed_iInter; intro
    all_goals
      apply isClosed_le
      all_goals first | exact continuous_const | exact continuous_apply _ | fun_prop
  have compact : IsCompact S :=
    (isCompact_Icc (a := (0 : W → ℝ)) (b := a + h)).of_isClosed_subset closed
      (fun _ hu => ⟨hu.1.1.1, hu.1.2⟩)
  have cont : Continuous (fun u => ∑ w, need a u w) :=
    continuous_finsetSum _ (fun w _ =>
      continuous_const.max ((continuous_apply w).sub continuous_const))
  obtain ⟨u, hu, hm⟩ := compact.exists_isMinOn ⟨v, hv, hr⟩ cont.continuousOn
  refine ⟨u, hu.1, hu.2, fun B => ⟨?_, fun hb => ⟨_, u, borrow hh hu.1 hb, hu.2⟩⟩⟩
  rintro ⟨y, w, hl, hw⟩
  exact (hm (show w ∈ S from ⟨hl.lifetime, hw⟩)).trans
    ((sum_le_sum fun i _ => hl.least i).trans hl.2.1)

/-- Separate indivisibility, permanent payment limits and temporary cash
shortfalls. Both grant tests use the same least whole bill. -/
theorem decomposition [Fintype J] [∀ j w, Decidable (hits j w)]
    (hf : ∀ j, 0 ≤ f j) (ha : ∀ w, 0 ≤ a w) (hh : ∀ w, 0 ≤ h w)
    (hall : CoversAll univ hits univ) :
    ∃ s x v u p q, CoversAll univ hits s ∧ Fractional hits x ∧
      (∀ t, CoversAll univ hits t → bill f s ≤ bill f t) ∧
      (∀ y, Fractional hits y → dotProduct f x ≤ dotProduct f y) ∧
      LiquidityPrices hits f (a + h) v p ∧ LiquidityPrices hits f a u q ∧
      0 ≤ bill f s - dotProduct f x ∧ 0 ≤ dotProduct f x - (∑ w, v w) ∧
      0 ≤ (∑ w, v w) - (∑ w, u w) ∧
      (∀ B, AffordableGrant hits f (a + h) B ↔ bill f s - (∑ w, v w) ≤ B) ∧
      ∀ B, AffordableGrant hits f a B ↔
        (bill f s - dotProduct f x) + (dotProduct f x - ∑ w, v w) +
          ((∑ w, v w) - ∑ w, u w) ≤ B := by
  obtain ⟨s, x, v, p, hs, hx, hp, hm, hl, hg, hf', _, hb⟩ :=
    grant_decomposition hf (show ∀ w, 0 ≤ (a + h) w from fun w => add_nonneg (ha w) (hh w)) hall
  obtain ⟨u, q, hq⟩ := liquidity_exists (hits := hits) hf ha
  have ht := (hq.relax hp (fun w => le_add_of_nonneg_right (hh w))).1
  refine ⟨s, x, v, u, p, q, hs, hx, hm, hl, hp, hq, hg, hf', ht, fun B => ?_, fun B => ?_⟩
  · rw [hb, sub_add_sub_cancel]
  · constructor
    · rintro ⟨t, y, ht', hy, he⟩
      linarith [hm t ht', hq.maximal hy]
    · exact fun he => ⟨s, u, hs, hq.1, by linarith⟩

/-- The least capital restoring lifetime receipts lies between the timing
shortfall and total harvest surplus. The lower bound uses the cash-only
supporting prices, not a presumption that every loan dollar saves a dollar. -/
theorem restore {u p q : W → ℝ} (hh : ∀ w, 0 ≤ h w)
    (hv : LiquidityPrices hits f (a + h) v p) (hu : LiquidityPrices hits f a u q) :
    ∃ y, Affordable hits f (a + h) y ∧ (∑ i, y i) = (∑ i, v i) ∧
      (∑ i, v i) - (∑ i, u i) ≤ (∑ i, need a y i) ∧
      (∑ i, need a y i) ≤ (∑ i, h i) ∧
      ∀ B, (∃ z w, Loan hits f a h B z w ∧ (∑ i, w i) = ∑ i, v i) ↔
        (∑ i, need a y i) ≤ B := by
  obtain ⟨y, hy, he, hb⟩ := minimum_bridge hh hv.1 (le_refl (∑ i, v i))
  have eq := le_antisymm (hv.maximal hy) he
  have hl := borrow hh hy (le_refl (∑ i, need a y i))
  refine ⟨y, hy, eq, ?_, sum_le_sum (fun i _ => (hl.1 i).2), fun B => ⟨?_, ?_⟩⟩
  · rw [← eq]
    apply (hu.2.2 _ _ hl.2.2).trans
    rw [add_sub_cancel_left]
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (hl.1 i).1 (hu.2.1 i).2
  · rintro ⟨z, w, hw, hw'⟩
    exact (hb B).mp ⟨z, w, hw, hw'.ge⟩
  · exact fun hB => ⟨_, y, borrow hh hy hB, eq⟩

/-- Singleton rows impose lifetime limits on receipts. They never provide
physical service or change the cost of a real project. -/
def limits (hits : J → W → Prop) : J ⊕ W → W → Prop :=
  Sum.elim hits (fun i w => i = w)

omit [Fintype W] in
private theorem capped [Finite W] {b : W → ℝ} :
    Affordable (limits hits) (Sum.elim f b) a v ↔
      Affordable hits f a v ∧ ∀ w, v w ≤ b w := by
  classical
  let _ := Fintype.ofFinite W
  have left (j : J) : univ.filter (limits hits (.inl j)) = univ.filter (hits j) := by
    ext w
    rw [mem_filter, mem_filter]
    rfl
  have right (i : W) : univ.filter (limits hits (.inr i)) = {i} := by
    ext w
    rw [mem_filter, mem_singleton, eq_comm (a := w), and_iff_right (mem_univ _)]
    rfl
  simp only [Affordable, stable_iff_priced, Priced, Sum.forall, left, right,
    sum_singleton, Sum.elim_inl, Sum.elim_inr]
  tauto

private theorem plan (hl : Loan hits f a h K z v) :
    Plan (limits hits) (Sum.elim f (a + h)) a (fun _ => 1) K z v :=
  ⟨fun i => (hl.1 i).1, by simpa [dotProduct] using hl.2.1,
    capped.mpr ⟨hl.2.2, hl.lifetime.2⟩⟩

/-- Under any principal limit there is an optimal repayable schedule.
Only actual shortfalls are advanced. The shared budget price bounds the
gain at any other limit, and a positive loan requires a tight household price. -/
theorem allocate [Finite J] (hf : ∀ j, 0 ≤ f j) (ha : ∀ w, 0 ≤ a w)
    (hh : ∀ w, 0 ≤ h w) (hk : 0 ≤ K) :
    ∃ (v p : W → ℝ) (r : ℝ), Loan hits f a h K (need a v) v ∧ (0 : ℝ) ≤ r ∧
      (∀ i, 0 ≤ p i ∧ p i ≤ r ∧ (0 < need a v i → p i = r)) ∧
      (K - ∑ i, need a v i) * r = 0 ∧
      ∀ L y u, Loan hits f a h L y u → (∑ i, u i) ≤ (∑ i, v i) + (L - K) * r := by
  let _ := Fintype.ofFinite J
  have hc : CoversAll univ (limits hits) univ :=
    fun w _ => ⟨Sum.inr w, mem_univ _, rfl⟩
  have hn : ∀ i, 0 ≤ Sum.elim f (a + h) i :=
    Sum.forall.mpr ⟨hf, fun w => add_nonneg (ha w) (hh w)⟩
  obtain ⟨z, v, p, r, hs⟩ := exists_support hn ha (fun _ => zero_le_one) hk le_rfl hc
  obtain ⟨hv, hb⟩ := capped.mp hs.1.2.2
  have small : ∀ w, need a v w ≤ z w := by
    intro w
    exact max_le (hs.1.1 w) (sub_le_iff_le_add'.mpr (hv.2 w))
  have hsum : (∑ i, need a v i) ≤ K :=
    (sum_le_sum (fun i _ => small i)).trans (by simpa [dotProduct] using hs.1.2.1)
  have hl := borrow hh (show Affordable hits f (a + h) v from ⟨hv.1, hb⟩) hsum
  have bound : ∀ L y u, Loan hits f a h L y u →
      (∑ i, u i) ≤ (∑ i, v i) + (L - K) * r := by
    intro L y u hu
    simpa [score] using hs.2.2.2 a L y u (plan hu)
  refine ⟨v, p, r, hl, hs.2.2.1, fun i => ⟨hs.2.1 i, ?_, ?_⟩, ?_, bound⟩
  · simpa using (hs.target i).1
  · intro hi
    simpa using (hs.target i).2 (hi.trans_le (small i))
  · have he := bound _ _ _ (borrow hh hl.lifetime (le_refl (∑ i, need a v i)))
    exact le_antisymm (by linarith) (mul_nonneg (sub_nonneg.mpr hsum) hs.2.2.1)

end MathEconLib.Examples.PortfolioCover.HarvestBridge
