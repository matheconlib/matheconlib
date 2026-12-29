/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.AssetPricing.CompressedCall
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Rounding a state report to price intervals

Assign each terminal price to a nearest conditional mean of the original report.
At strike K compare with the original exercise decisions at the two adjacent
means. Their combined regret pays for the rounded report's exercise errors.
Null cells and repeated prices need no positivity assumption.
-/
@[expose] public noncomputable section
namespace MathEconLib.Examples.CompressedCall
open Finset MathEconLib.Probability

variable {S B : Type*} [Fintype S] [Fintype B] [DecidableEq B]
  (x : S → ℝ) (r : S → B) (p : FinDist S)

/-- Each label contains all observations between any two prices it reports. -/
def IntervalReport {ι β : Type*} (price : ι → ℝ) (report : ι → β) : Prop :=
  ∀ i j k, price i ≤ price j → price j ≤ price k → report i = report k → report i = report j

private def center (b : B) : ℝ :=
  (∑ i ∈ univ with r i = b, p.pmf i * x i) / ∑ i ∈ univ with r i = b, p.pmf i

omit [Fintype B] in
private theorem net (b : B) (t : ℝ) :
    (∑ i ∈ univ with r i = b, p.pmf i * (x i - t)) =
      (∑ i ∈ univ with r i = b, p.pmf i) * (center x r p b - t) := by
  let s := univ.filter fun i => r i = b
  unfold center
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  congr 1
  by_cases h : (∑ i ∈ s, p.pmf i) = 0
  · have hz := (sum_eq_zero_iff_of_nonneg (s := s) (fun i _ => p.nonneg i)).mp h
    have e : (∑ i ∈ s, p.pmf i * x i) = 0 :=
      sum_eq_zero fun i hi => by rw [hz i hi, zero_mul]
    change (∑ i ∈ s, p.pmf i * x i) = (∑ i ∈ s, p.pmf i) * _
    rw [e, h, zero_mul]
  exact (mul_div_cancel₀ _ h).symm

private def regret (u t : ℝ) (exercise : Bool) : ℝ :=
  max 0 (u - t) - if exercise then u - t else 0

private theorem account (t : ℝ) (d : B → Bool) :
    (∑ i, p.pmf i * regret (x i) t (d (r i))) =
      call x p t - ∑ b, if d b then (∑ i ∈ univ with r i = b, p.pmf i * (x i - t)) else 0 := by
  simp only [regret, mul_sub, sum_sub_distrib, call, FinDist.expect, smul_eq_mul]
  congr 1
  rw [← sum_fiberwise univ r]
  refine sum_congr rfl fun b _ => ?_
  split
  · rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2, ite_eq_left ‹d b = true›, mul_sub]
  · apply sum_eq_zero
    intro i hi
    rw [(mem_filter.mp hi).2, ite_eq_right ‹¬d b = true›, mul_zero]

private theorem optimal (d : B → Bool) (t : ℝ)
    (h : ∀ b, if d b then t ≤ center x r p b else center x r p b ≤ t) :
    (∑ i, p.pmf i * regret (x i) t (d (r i))) = call x p t - compressed x r p t := by
  rw [account]
  unfold compressed
  congr 1
  refine sum_congr rfl fun b _ => ?_
  rw [net]
  have hw : 0 ≤ ∑ i ∈ univ with r i = b, p.pmf i := sum_nonneg fun i _ => p.nonneg i
  specialize h b
  split at h
  · rw [ite_eq_left ‹d b = true›, max_eq_right (mul_nonneg hw (sub_nonneg.mpr h))]
  · rw [ite_eq_right ‹¬d b = true›,
      max_eq_left (mul_nonpos_of_nonneg_of_nonpos hw (sub_nonpos.mpr h))]

private theorem midpoint {u a b : ℝ} (ha : a < b) (h : |u - a| ≤ |u - b|) :
    2 * u ≤ a + b := by
  rcases le_total u b with e | e
  · rw [abs_of_nonpos (sub_nonpos.mpr e)] at h
    linarith [le_abs_self (u - a)]
  rw [abs_of_nonneg (sub_nonneg.mpr e)] at h
  linarith [le_abs_self (u - a)]

omit [Fintype S] [Fintype B] [DecidableEq B] in
private theorem nearest [Finite B] [Nonempty B] (m : B → ℝ) :
    ∃ q : S → B, IntervalReport x q ∧ ∀ i b, |x i - m (q i)| ≤ |x i - m b| := by
  classical
  let _ := Fintype.ofFinite B
  choose f _ hf using fun y : ℝ => univ.exists_min_image (fun b => |y - m b|) univ_nonempty
  let q := fun i => Function.invFun m (m (f (x i)))
  have eq (i : S) : m (q i) = m (f (x i)) := Function.invFun_eq (Set.mem_range_self _)
  have close (i : S) (b : B) : |x i - m (q i)| ≤ |x i - m b| := by
    rw [eq]
    exact hf _ b (mem_univ b)
  have mono (i j : S) (h : x i ≤ x j) : m (q i) ≤ m (q j) := by
    rcases h.eq_or_lt with e | e
    · rw [eq, eq, e]
    by_contra! bad
    have lo := midpoint bad (close j (q i))
    have hi := midpoint (show -m (q i) < -m (q j) by linarith)
      (u := -x i) (by simpa only [neg_sub_neg, abs_sub_comm] using close i (q j))
    linarith
  refine ⟨q, ?_, close⟩
  intro i j k hij hjk e
  have h := mono j k hjk
  rw [← e] at h
  have same := (mono i j hij).antisymm h
  rw [eq, eq] at same
  exact congrArg (Function.invFun m) same

omit [Fintype S] [Fintype B] [DecidableEq B] in
private theorem bracket [Finite B] (m : B → ℝ) (K : ℝ) :
    ∃ a b : ℝ, a ≤ K ∧ K ≤ b ∧
      (∀ j, m j ≤ K → m j ≤ a ∧ ∃ i, m i = a) ∧
      (∀ j, K < m j → K < b ∧ b ≤ m j ∧ ∃ i, m i = b) := by
  classical
  let _ := Fintype.ofFinite B
  have left : ∃ a, a ≤ K ∧ ∀ j, m j ≤ K → m j ≤ a ∧ ∃ i, m i = a := by
    let s := univ.filter fun i => m i ≤ K
    by_cases h : s.Nonempty
    · obtain ⟨i, hi, hi'⟩ := s.exists_max_image m h
      exact ⟨m i, (mem_filter.mp hi).2, fun j hj =>
        ⟨hi' j (mem_filter.mpr ⟨mem_univ _, hj⟩), i, rfl⟩⟩
    exact ⟨K, le_rfl, fun j hj => (h ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩).elim⟩
  obtain ⟨a, ha, l⟩ := left
  let s := univ.filter fun i => K < m i
  by_cases h : s.Nonempty
  · obtain ⟨i, hi, hi'⟩ := s.exists_min_image m h
    exact ⟨a, m i, ha, (mem_filter.mp hi).2.le, l, fun j hj =>
      ⟨(mem_filter.mp hi).2, hi' j (mem_filter.mpr ⟨mem_univ _, hj⟩), i, rfl⟩⟩
  exact ⟨a, K, ha, le_rfl, l, fun j hj => (h ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩).elim⟩

/-- Rounding each price to a nearest report mean costs at most the sum of the
original losses at two strikes bracketing the requested strike. -/
theorem interval_rounding :
    ∃ q : S → B, IntervalReport x q ∧ ∀ K : ℝ, ∃ a b : ℝ, a ≤ K ∧ K ≤ b ∧
      call x p K - compressed x q p K ≤
        (call x p a - compressed x r p a) + (call x p b - compressed x r p b) := by
  classical
  cases isEmpty_or_nonempty B with
  | inl he =>
    let _ : IsEmpty S := ⟨fun i => he.false (r i)⟩
    have h := p.sum_one
    simp at h
  | inr hb =>
    let m := center x r p
    obtain ⟨q, hq, near⟩ := nearest x m
    refine ⟨q, hq, fun K => ?_⟩
    obtain ⟨a, b, ha, hb', left, right⟩ := bracket m K
    let d := fun j => decide (K < m j)
    have good (t : ℝ) (lo : a ≤ t) (hi : t ≤ b) (j : B) :
        if d j then t ≤ center x r p j else center x r p j ≤ t := by
      simp only [d, decide_eq_true_eq]
      split
      · exact hi.trans (right j ‹_›).2.1
      · exact (left j (le_of_not_gt ‹_›)).1.trans lo
    refine ⟨a, b, ha, hb', ?_⟩
    rw [← optimal x r p d a (good a le_rfl (ha.trans hb')),
        ← optimal x r p d b (good b (ha.trans hb') le_rfl)]
    apply le_trans (b := ∑ i, p.pmf i * regret (x i) K (d (q i)))
    · rw [account]
      apply sub_le_sub_left
      unfold compressed
      apply sum_le_sum
      intro j _
      split
      · exact le_max_right _ _
      · exact le_max_left _ _
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (p.nonneg i)
    have up (h : m (q i) ≤ K) (e : K < m (r i)) : 2 * x i ≤ a + b := by
      obtain ⟨lt, -, j, hj⟩ := right _ e
      have hn := near i j
      rw [hj] at hn
      linarith [midpoint (h.trans_lt lt) hn, (left _ h).1]
    have down (h : K < m (q i)) (e : m (r i) ≤ K) : a + b ≤ 2 * x i := by
      obtain ⟨-, j, hj⟩ := left _ e
      have hn := near i j
      rw [hj] at hn
      have aux := midpoint (show -m (q i) < -a by linarith) (u := -x i)
        (by simpa only [neg_sub_neg, abs_sub_comm] using hn)
      linarith [(right _ h).2.1]
    simp only [regret, d, decide_eq_true_eq, max_def]
    grind

/-- A uniform error guarantee survives restriction to price intervals with
a factor of two and no increase in alphabet size. -/
theorem interval_two {ε : ℝ} (h : ∀ t, call x p t - compressed x r p t ≤ ε) :
    ∃ q : S → B, IntervalReport x q ∧ ∀ t, call x p t - compressed x q p t ≤ 2 * ε := by
  obtain ⟨q, hq, he⟩ := interval_rounding x r p
  refine ⟨q, hq, fun t => ?_⟩
  obtain ⟨a, b, -, -, hab⟩ := he t
  linarith [h a, h b]

end MathEconLib.Examples.CompressedCall
