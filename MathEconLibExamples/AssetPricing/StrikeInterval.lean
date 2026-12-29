/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.AssetPricing.CompressedCall
public import MathEconLib.Probability.FinDist.ConditionalExpect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact call reporting on a strike interval

The pricing law is known before a price report is designed. The strike is chosen later.
One label per distinct clipped price on support is necessary and sufficient. Each label
retains the original conditional mean and probability. Only the label is clipped.

The support argument adapts Sven Benson's 0BSD downside proof in AgriLib #15
(bd7d153609b9fdf970557def7aa4934caa6c34b2). The conditional expectation and
finite budget statements use MathEconLib's pricing distribution directly.
-/
@[expose] public noncomputable section
open MathEconLib.Probability Finset
namespace MathEconLib.Examples.CompressedCall
variable {S B : Type*} [Fintype S] [Fintype B] [DecidableEq B]
  (x : S → ℝ) (r : S → B) (p : FinDist S) (t : ℝ)

/-- The net-payoff formula computes the call on each conditional mean, including
null cells whose fallback mean receives zero mass. -/
theorem compressed_eq_conditional :
    compressed x r p t = ∑ b, p.probEvent {i | r i = b} *
      max 0 ((p.conditionalOnOrSelf {i | r i = b}).expect x - t) := by
  unfold compressed
  refine sum_congr rfl fun b _ => ?_
  let e : Set S := {i | r i = b}
  have h := p.probEvent_smul_expect_conditionalOnOrSelf e (fun i => x i - t)
  rw [FinDist.expect_sub, FinDist.expect_const, smul_eq_mul] at h
  rw [mul_max_of_nonneg _ _ (p.probEvent_nonneg _), mul_zero, h, FinDist.expect_eq_sum,
    sum_filter]
  simp only [e, Set.mem_ofPred_eq, smul_eq_mul, mul_ite, mul_zero]

private def offsetLoss (b : B) : ℝ :=
  min (∑ i ∈ univ with r i = b, p.pmf i * max 0 (t - x i))
    (∑ i ∈ univ with r i = b, p.pmf i * max 0 (x i - t))

private theorem loss_eq_sum :
    call x p t - compressed x r p t = ∑ b, offsetLoss x r p t b := by
  unfold call compressed
  rw [FinDist.expect_eq_sum]
  simp only [smul_eq_mul]
  rw [← sum_fiberwise univ r (fun i => p.pmf i * max 0 (x i - t)), ← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  let s := univ.filter fun i => r i = b
  let D := ∑ i ∈ s, p.pmf i * max 0 (t - x i)
  let U := ∑ i ∈ s, p.pmf i * max 0 (x i - t)
  have net : (∑ i ∈ s, p.pmf i * (x i - t)) = U - D := by
    unfold U D
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sub]
    congr 1
    rcases le_total (x i) t with e | e
    · rw [max_eq_left (sub_nonpos.mpr e), max_eq_right (sub_nonneg.mpr e)]
      linarith
    · rw [max_eq_right (sub_nonneg.mpr e), max_eq_left (sub_nonpos.mpr e), sub_zero]
  have cancel : U - max 0 (U - D) = min D U := by
    rcases le_total U D with e | e
    · rw [max_eq_left (sub_nonpos.mpr e), min_eq_right e, sub_zero]
    · rw [max_eq_right (sub_nonneg.mpr e), min_eq_left e, sub_sub_cancel]
  rw [show (∑ i ∈ univ with r i = b, p.pmf i * (x i - t)) = U - D from net]
  exact cancel

/-- A report is exact precisely when no positive-weight pair in one cell
strictly straddles the strike. Ties may go on either side. -/
theorem exact_iff_no_straddle :
    compressed x r p t = call x p t ↔
      ∀ i j, 0 < p.pmf i → 0 < p.pmf j → r i = r j → x i < t → x j ≤ t := by
  have hd (i : S) := mul_nonneg (p.nonneg i) (le_max_left (0 : ℝ) (t - x i))
  have hu (i : S) := mul_nonneg (p.nonneg i) (le_max_left (0 : ℝ) (x i - t))
  rw [eq_comm, ← sub_eq_zero, loss_eq_sum, sum_eq_zero_iff_of_nonneg
    (fun b _ => show 0 ≤ offsetLoss x r p t b from le_min
      (sum_nonneg fun i _ => hd i) (sum_nonneg fun i _ => hu i))]
  constructor
  · intro h i j hi hj hr hit
    by_contra! hgt
    have hp : 0 < offsetLoss x r p t (r j) := by
      apply lt_min
      · exact lt_of_lt_of_le (mul_pos hi (lt_of_lt_of_le (sub_pos.mpr hit) (le_max_right _ _)))
          (single_le_sum (f := fun k => p.pmf k * max 0 (t - x k)) (fun k _ => hd k)
            (mem_filter.mpr ⟨mem_univ i, hr⟩))
      · exact lt_of_lt_of_le (mul_pos hj (lt_of_lt_of_le
          (sub_pos.mpr hgt) (le_max_right _ _)))
          (single_le_sum (f := fun k => p.pmf k * max 0 (x k - t)) (fun k _ => hu k)
            (mem_filter.mpr ⟨mem_univ j, rfl⟩))
    exact hp.ne' (h _ (mem_univ _))
  · intro h b _
    unfold offsetLoss
    apply le_antisymm _ (le_min (sum_nonneg fun i _ => hd i) (sum_nonneg fun i _ => hu i))
    by_cases hh : ∃ i, 0 < p.pmf i ∧ r i = b ∧ x i < t
    · obtain ⟨i, hi, hb, hit⟩ := hh
      apply (min_le_right _ _).trans
      apply le_of_eq
      apply sum_eq_zero
      intro j hj
      rcases (p.nonneg j).eq_or_lt with hz | hjw
      · rw [← hz, zero_mul]
      have hle : x j ≤ t := by
        by_contra! hgt
        exact hgt.not_ge (h i j hi hjw (hb.trans (mem_filter.mp hj).2.symm) hit)
      rw [max_eq_left (sub_nonpos.mpr hle), mul_zero]
    · apply (min_le_left _ _).trans
      apply le_of_eq
      apply sum_eq_zero
      intro i hi
      rcases (p.nonneg i).eq_or_lt with hz | hiw
      · rw [← hz, zero_mul]
      have hle : t ≤ x i := le_of_not_gt fun hlt => hh ⟨i, hiw, (mem_filter.mp hi).2, hlt⟩
      rw [max_eq_left (sub_nonpos.mpr hle), mul_zero]

/-- A report chosen before the strike is known works on the closed band of positive width
exactly when its label determines the price clipped to the band on support. -/
theorem exact_interval_iff {a b : ℝ} (hab : a < b) :
    (∀ u : ℝ, a ≤ u → u ≤ b → compressed x r p u = call x p u) ↔
      ∀ i j, 0 < p.pmf i → 0 < p.pmf j → r i = r j →
        max a (min b (x i)) = max a (min b (x j)) := by
  constructor
  · intro h
    have step : ∀ i j, 0 < p.pmf i → 0 < p.pmf j → r i = r j →
        max a (min b (x j)) ≤ max a (min b (x i)) := by
      intro i j hi hj hr
      by_contra! hlt
      obtain ⟨u, hl, hu⟩ := exists_between hlt
      obtain ⟨ha, hiu⟩ := max_lt_iff.mp hl
      have hub := lt_min_iff.mp ((lt_max_iff.mp hu).resolve_left ha.not_gt)
      have hit := (min_lt_iff.mp hiu).resolve_left hub.1.not_gt
      exact hub.2.not_ge ((exact_iff_no_straddle x r p u).mp
        (h u ha.le hub.1.le) i j hi hj hr hit)
    exact fun i j hi hj hr => le_antisymm (step j i hj hi hr.symm) (step i j hi hj hr)
  · intro h u ha hb
    apply (exact_iff_no_straddle x r p u).mpr
    intro i j hi hj hr hit
    by_contra! hgt
    have eq := h i j hi hj hr
    have h1 : a < min b (x j) := lt_min hab (ha.trans_lt hgt)
    have h2 : x i < min b (x j) := lt_min (hit.trans_le hb) (hit.trans hgt)
    exact (max_lt h1 ((min_le_right _ _).trans_lt h2)).not_ge
      ((le_max_right _ _).trans eq.ge)

/-- The number of distinct clipped prices on support is a lower bound on
the number of labels actually used there, even with unused report codes. -/
theorem interval_label_bound {a b : ℝ} (hab : a < b)
    (he : ∀ u : ℝ, a ≤ u → u ≤ b → compressed x r p u = call x p u) :
    let s := univ.filter fun i => 0 < p.pmf i
    (s.image fun i => max a (min b (x i))).card ≤ (s.image r).card := by
  classical
  let y := fun i => max a (min b (x i))
  let d := fun c => if h : ∃ i, 0 < p.pmf i ∧ r i = c then y h.choose else a
  apply card_le_card_of_surjOn d
  intro z hz
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
  refine ⟨r i, mem_image_of_mem _ hi, ?_⟩
  have hp := (mem_filter.mp hi).2
  have h : ∃ j, 0 < p.pmf j ∧ r j = r i := ⟨i, hp, rfl⟩
  unfold d
  rw [dite_eq_left h]
  exact (exact_interval_iff x r p hab).mp he _ _ h.choose_spec.1 hp h.choose_spec.2

/-- A budget of n labels is feasible exactly when it covers the distinct clipped
prices of positive-probability states. Null states reuse an occupied label. -/
theorem interval_budget_iff (n : ℕ) {a b : ℝ} (hab : a < b) :
    (∃ q : S → Fin n, ∀ u : ℝ, a ≤ u → u ≤ b → compressed x q p u = call x p u) ↔
      ((univ.filter fun i => 0 < p.pmf i).image fun i => max a (min b (x i))).card ≤ n := by
  classical
  let s := univ.filter fun i => 0 < p.pmf i
  let y := fun i => max a (min b (x i))
  constructor
  · rintro ⟨q, hq⟩
    exact (interval_label_bound x q p hab hq).trans (by
      simpa only [Fintype.card_fin] using (card_le_univ (s.image q)))
  · intro h
    have hs : s.Nonempty := by
      by_contra he
      have hz : ∑ i, p.pmf i = 0 := by
        apply sum_eq_zero
        intro i _
        exact le_antisymm (le_of_not_gt fun hi => he ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩)
          (p.nonneg i)
      exact one_ne_zero (p.sum_one.symm.trans hz)
    obtain ⟨j, hj⟩ := hs
    let e : ↥(s.image y) ↪ Fin n := (Fintype.equivFin ↥(s.image y)).toEmbedding.trans
      (Fin.castLEEmb (by rw [Fintype.card_coe]; exact h))
    let q : S → Fin n := fun i =>
      if hi : i ∈ s then e ⟨y i, mem_image_of_mem _ hi⟩ else e ⟨y j, mem_image_of_mem _ hj⟩
    refine ⟨q, (exact_interval_iff x q p hab).mpr ?_⟩
    intro i k hi hk he
    have hi' : i ∈ s := mem_filter.mpr ⟨mem_univ i, hi⟩
    have hk' : k ∈ s := mem_filter.mpr ⟨mem_univ k, hk⟩
    simp only [q, dite_eq_left hi', dite_eq_left hk'] at he
    exact congrArg Subtype.val (e.injective he)

/-- The minimum budget also holds directly for pricing at conditional means.
The zero-mass convention of conditionalOnOrSelf does not affect the threshold. -/
theorem conditional_budget_iff (n : ℕ) {a b : ℝ} (hab : a < b) :
    (∃ q : S → Fin n, ∀ u : ℝ, a ≤ u → u ≤ b →
      (∑ c, p.probEvent {i | q i = c} *
        max 0 ((p.conditionalOnOrSelf {i | q i = c}).expect x - u)) = call x p u) ↔
      ((univ.filter fun i => 0 < p.pmf i).image fun i => max a (min b (x i))).card ≤ n := by
  simpa only [compressed_eq_conditional] using interval_budget_iff x p n hab

/-- Endpoint tests miss the entire midpoint value, even under a full-support law.
The same pair refutes the clipped test for a singleton interval. -/
theorem endpoints_insufficient :
    let μ : FinDist Bool := ⟨fun _ => 1/2, by intro; norm_num,
      by norm_num [Fintype.univ_bool]⟩
    let X := fun i : Bool => if i = false then (0 : ℝ) else 4
    let q := fun _ : Bool => ()
    compressed X q μ 0 = call X μ 0 ∧ compressed X q μ 4 = call X μ 4 ∧
    max 2 (min 2 (X false)) = max 2 (min 2 (X true)) ∧
    compressed X q μ 2 = 0 ∧ call X μ 2 = 1 := by
  norm_num [call, compressed, FinDist.expect_eq_sum, Fintype.univ_bool, Fintype.univ_unit,
    sum_filter, max_def, min_def]

end MathEconLib.Examples.CompressedCall
