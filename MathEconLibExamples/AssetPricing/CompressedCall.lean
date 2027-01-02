/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# How many price labels suffice to value all European calls?

Fix a report of terminal prices before the pricing distribution and strike are supplied.
The valuation uses each label's probability and first moment under that distribution.
Values are undiscounted. No existence or uniqueness of a pricing law is asserted.

The alphabet budget is feasible exactly when it can separate every collection of states
with price distances strictly above four times the tolerance. The upper bound uses a
one-dimensional interval cover. For necessity an equal mixture on any conflicting pair
suffices. A law fixed in advance could ignore those states entirely.

Adapted from the author's 0BSD AgriLib proofs of report spread and packing
(https://github.com/Svyable/AgriLib/tree/d331672ac3a8d5463362c001da064e3102045491).
The finite-alphabet equivalence below uses FinDist directly.
-/
@[expose] public noncomputable section
open MathEconLib.Probability Finset
namespace MathEconLib.Examples.CompressedCall
variable {S B : Type*} (x : S → ℝ)

/-- A packing in the line and a matching one-sided cover, including ties. -/
private theorem packing_cover {d : ℝ} (hd : 0 ≤ d) (s : Finset S) :
    ∃ a : Finset S, a ⊆ s ∧
      (∀ i ∈ a, ∀ j ∈ a, x i ≤ x j + d → x j ≤ x i + d → i = j) ∧
      ∀ j ∈ s, ∃ i ∈ a, x i ≤ x j ∧ x j ≤ x i + d := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain he | hn := s.eq_empty_or_nonempty
    · subst s
      exact ⟨∅, by simp⟩
    obtain ⟨l, hl, hmin⟩ := s.exists_min_image x hn
    let t := s.filter fun j => x l + d < x j
    have hsub : t ⊂ s := by
      refine ⟨filter_subset _ _, fun h => ?_⟩
      exact (mem_filter.mp (h hl)).2.not_ge (le_add_of_nonneg_right hd)
    obtain ⟨a, ha, sep, cov⟩ := ih t hsub
    have far : ∀ j ∈ a, x l + d < x j := fun j hj => (mem_filter.mp (ha hj)).2
    refine ⟨insert l a, insert_subset hl (ha.trans hsub.1), ?_, ?_⟩
    · intro i hi j hj h k
      rcases mem_insert.mp hi with hi | hai
      · subst i
        rcases mem_insert.mp hj with hj | haj
        · exact hj.symm
        · exact ((far _ haj).not_ge k).elim
      rcases mem_insert.mp hj with hj | haj
      · subst j
        exact ((far _ hai).not_ge h).elim
      exact sep _ hai _ haj h k
    · intro j hj
      rcases le_or_gt (x j) (x l + d) with h | h
      · exact ⟨l, mem_insert_self .., hmin j hj, h⟩
      obtain ⟨i, hi, h⟩ := cov j (mem_filter.mpr ⟨hj, h⟩)
      exact ⟨i, mem_insert_of_mem hi, h⟩


variable [Fintype S] [Fintype B] [DecidableEq B]
  (r : S → B) (p : FinDist S) (k : ℝ)

/-- Undiscounted European call. -/
def call : ℝ := p.expect (fun i => max 0 (x i - k))

/-- Evaluate a call on each report's conditional mean. -/
def compressed : ℝ :=
  ∑ b, max 0 (∑ i ∈ univ with r i = b, p.pmf i * (x i - k))

omit [Fintype S] in
private theorem cell_bound (d : ℝ) (w : S → ℝ) (hw : ∀ i, 0 ≤ w i) (t : ℝ) (s : Finset S)
    (hd : ∀ i ∈ s, ∀ j ∈ s, x j - x i ≤ d) :
    4 * min (∑ i ∈ s, w i * max 0 (t - x i)) (∑ i ∈ s, w i * max 0 (x i - t)) ≤
      d * ∑ i ∈ s, w i := by
  obtain hs | hs := s.eq_empty_or_nonempty
  · simp [hs]
  obtain ⟨l, hl, lo⟩ := s.exists_min_image x hs
  obtain ⟨u, hu, hi⟩ := s.exists_max_image x hs
  have hm := sum_nonneg (s := s) (fun i _ => hw i)
  have h0 := mul_nonneg (show 0 ≤ d by linarith only [hd l hl l hl]) hm
  by_cases h : t ≤ x l
  · have hz : (∑ i ∈ s, w i * max 0 (t - x i)) = 0 := by
      apply sum_eq_zero
      intro i hi'
      rw [max_eq_left (sub_nonpos.mpr (h.trans (lo i hi'))), mul_zero]
    rw [hz]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (min_le_left _ _)) h0
  by_cases k : x u ≤ t
  · have hz : (∑ i ∈ s, w i * max 0 (x i - t)) = 0 := by
      apply sum_eq_zero
      intro i hi'
      rw [max_eq_left (sub_nonpos.mpr ((hi i hi').trans k)), mul_zero]
    rw [hz]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (min_le_right _ _)) h0
  let a := t - x l
  let b := x u - t
  have ha : 0 < a := sub_pos.mpr (lt_of_not_ge h)
  have hb : 0 < b := sub_pos.mpr (lt_of_not_ge k)
  have hab : a + b ≤ d := by unfold a b; linarith only [hd l hl u hu]
  let D := ∑ i ∈ s, w i * max 0 (t - x i)
  let U := ∑ i ∈ s, w i * max 0 (x i - t)
  have hs' : b * D + a * U ≤ a * b * ∑ i ∈ s, w i := by
    unfold D U
    rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro i hi'
    rcases le_total t (x i) with e | e
    · rw [max_eq_left (sub_nonpos.mpr e), max_eq_right (sub_nonneg.mpr e)]
      have f : x i - t ≤ b := sub_le_sub_right (hi i hi') t
      nlinarith only [mul_le_mul_of_nonneg_left f (mul_nonneg ha.le (hw i))]
    · rw [max_eq_right (sub_nonneg.mpr e), max_eq_left (sub_nonpos.mpr e)]
      have f : t - x i ≤ a := sub_le_sub_left (lo i hi') t
      nlinarith only [mul_le_mul_of_nonneg_left f (mul_nonneg hb.le (hw i))]
  have hmin : (a + b) * min D U ≤ a * b * ∑ i ∈ s, w i := by
    rw [add_mul, add_comm (a * _)]
    exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (min_le_left D U) hb.le)
      (mul_le_mul_of_nonneg_left (min_le_right D U) ha.le)) hs'
  have hp := add_pos ha hb
  have hq : 4 * (a * b) ≤ (a + b) * d := by
    nlinarith only [sq_nonneg (a-b), mul_le_mul_of_nonneg_left hab hp.le]
  apply le_of_mul_le_mul_left _ hp
  change (a + b) * (4 * min D U) ≤ _
  nlinarith only [mul_le_mul_of_nonneg_right hq hm, hmin]


private theorem gap_bound (ε : ℝ) (h : ∀ i j, r i = r j → x j - x i ≤ 4 * ε) :
    call x p k - compressed x r p k ≤ ε := by
  have main : 4 * (call x p k - compressed x r p k) ≤ 4 * ε * ∑ i, p.pmf i := by
    unfold call compressed
    rw [FinDist.expect_eq_sum]
    simp only [smul_eq_mul]
    rw [← sum_fiberwise univ r (fun i => p.pmf i * max 0 (x i - k)),
      ← sum_sub_distrib, ← sum_fiberwise univ r p.pmf, mul_sum, mul_sum]
    apply sum_le_sum
    intro b _
    let s := univ.filter fun i => r i = b
    let D := ∑ i ∈ s, p.pmf i * max 0 (k - x i)
    let U := ∑ i ∈ s, p.pmf i * max 0 (x i - k)
    have net : (∑ i ∈ s, p.pmf i * (x i - k)) = U - D := by
      unfold U D
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sub]
      congr 1
      rcases le_total (x i) k with e | e
      · rw [max_eq_left (sub_nonpos.mpr e), max_eq_right (sub_nonneg.mpr e)]
        linarith
      · rw [max_eq_right (sub_nonneg.mpr e), max_eq_left (sub_nonpos.mpr e), sub_zero]
    have cancel : U - max 0 (U - D) = min D U := by
      rcases le_total U D with e | e
      · rw [max_eq_left (sub_nonpos.mpr e), min_eq_right e, sub_zero]
      · rw [max_eq_right (sub_nonneg.mpr e), min_eq_left e, sub_sub_cancel]
    change 4 * (U - max 0 (∑ i ∈ s, p.pmf i * (x i - k))) ≤ _
    rw [net, cancel]
    exact cell_bound x (4 * ε) p.pmf p.nonneg k s fun i hi j hj =>
      h i j ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  rw [p.sum_one, mul_one] at main
  linarith

/-- The universal error budget is equivalent to a within-report spread test.
The necessity direction needs only equal mixtures of pairs of states. -/
theorem call_error_iff (ε : ℝ) :
    (∀ μ : FinDist S, ∀ K : ℝ, call x μ K - compressed x r μ K ≤ ε) ↔
      ∀ i j, r i = r j → x j - x i ≤ 4 * ε := by
  classical
  constructor
  · intro h i j hij
    let w := fun s => (if s = i then (1/2 : ℝ) else 0) + (if s = j then 1/2 else 0)
    have hw : ∀ s, 0 ≤ w s := by
      intro s
      unfold w
      split_ifs <;> norm_num
    have mass : ∑ s, w s = 1 := by
      simp [w, sum_add_distrib]
      norm_num
    let μ : FinDist S := ⟨w, hw, mass⟩
    let K := (x i + x j) / 2
    have H := h μ K
    have pool : compressed x r μ K = 0 := by
      unfold compressed
      apply sum_eq_zero
      intro b _
      change max 0 (∑ s ∈ univ with r s = b, w s * (x s - K)) = 0
      simp only [w, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq',
        mem_filter, mem_univ, true_and, hij]
      apply max_eq_left
      unfold K
      split <;> linarith
    rw [pool, sub_zero] at H
    change ∑ s, w s • max 0 (x s - K) ≤ ε at H
    simp only [smul_eq_mul, w, add_mul, ite_mul, zero_mul, sum_add_distrib,
      sum_ite_eq', mem_univ, ite_true] at H
    unfold K at H
    linarith only [H, le_max_left (0 : ℝ) (x i - (x i + x j)/2),
      le_max_right (0 : ℝ) (x j - (x i + x j)/2)]
  · intro h μ K
    exact gap_bound x r μ K ε h

/-- A budget of n public labels suffices iff every packing has at most n members.
States exactly four tolerances apart can still share a label. -/
theorem budget_iff (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (∃ f : S → Fin n, ∀ μ : FinDist S, ∀ K, call x μ K - compressed x f μ K ≤ ε) ↔
      ∀ a : Finset S, (∀ i ∈ a, ∀ j ∈ a, i ≠ j → 4 * ε < |x i - x j|) → a.card ≤ n := by
  classical
  constructor
  · rintro ⟨f, hf⟩ a sep
    have h := (call_error_iff x f ε).mp hf
    have inj : Set.InjOn f ↑a := by
      intro i hi j hj eq
      by_contra ne
      exact (sep i hi j hj ne).not_ge (abs_le.mpr
        ⟨by linarith [h i j eq], h j i eq.symm⟩)
    rw [← card_image_iff.mpr inj]
    simpa using card_le_univ (a.image f)
  · intro bound
    obtain ⟨a, -, sep, cov⟩ := packing_cover x (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hε) univ
    have ha : a.card ≤ n := by
      apply bound
      intro i hi j hj ne
      by_contra! le
      obtain ⟨lo, up⟩ := abs_le.mp le
      exact ne (sep i hi j hj (by linarith) (by linarith))
    choose q hq h using fun j => cov j (mem_univ j)
    let code : ↥a ↪ Fin n := (Fintype.equivFin ↥a).toEmbedding.trans
      (Fin.castLEEmb (by simpa using ha))
    refine ⟨fun i => code ⟨q i, hq i⟩, (call_error_iff _ _ _).mpr ?_⟩
    intro i j eq
    have same : q i = q j := congrArg Subtype.val (code.injective eq)
    have hj := (h j).2
    rw [← same] at hj
    linarith [(h i).1]

end MathEconLib.Examples.CompressedCall
