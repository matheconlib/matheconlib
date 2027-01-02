/-
Copyright (c) 2026 Sven Hardy Benson, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson, Bo Cowgill
-/
module

public import MathEconLib.Choice.Maximizers
public import MathEconLibExamples.Choice.SerialExpansion
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Profit-maximizing throughput in a series production chain

Every stage handles the same output. Divisible expansion costs the stage price
times its shortfall. The unit revenue is net of non-capital variable costs.
One-sided expansion costs at a capacity breakpoint retain all optimal ties.
-/

@[expose] public section

namespace MathEconLibExamples.ChainThroughput

open MathEconLib MathEconLib.Preferences
open MathEconLib.Examples.Choice.SerialExpansion (spend shortfall)

variable {I : Type*} [Fintype I]

/-- Profit after buying exactly the capacity shortfalls. -/
noncomputable def profit (c p : I → ℝ) (v q : ℝ) : ℝ :=
  v * q - spend c p q

/-- Unit cost saved by slightly lowering throughput. -/
noncomputable def leftCost (c p : I → ℝ) (q : ℝ) : ℝ :=
  ∑ i, if c i < q then p i else 0

/-- Unit cost incurred by slightly raising throughput. -/
noncomputable def rightCost (c p : I → ℝ) (q : ℝ) : ℝ :=
  ∑ i, if c i ≤ q then p i else 0

variable {c p : I → ℝ} {v q r : ℝ}

private theorem bounds (hp : ∀ i, 0 ≤ p i) (q r : ℝ) :
    rightCost c p q * (r - q) ≤
      (∑ i, p i * max 0 (r - c i)) - ∑ i, p i * max 0 (q - c i) ∧
    (∑ i, p i * max 0 (r - c i)) - (∑ i, p i * max 0 (q - c i)) ≤
      leftCost c p r * (r - q) := by
  simpa only [WeightedShortfall.loss, rightCost, leftCost, Pi.neg_apply, neg_sub_neg,
    neg_le_neg_iff, neg_lt_neg_iff, Finset.sum_filter, max_comm] using
    WeightedShortfall.loss_sub_bounds p (-c) hp (-r) (-q)

/-- Global optimality follows from the two one-sided comparisons. -/
theorem optimal_of_bounds (hp : ∀ i, 0 ≤ p i) (hq : 0 ≤ q)
    (hl : 0 < q → leftCost c p q ≤ v) (hr : v ≤ rightCost c p q) :
    q ∈ Choice.maximizers (Preference.ofUtility (profit c p v)) (Set.Ici 0) := by
  rw [Choice.mem_maximizers_ofUtility]
  refine ⟨hq, fun r (h : 0 ≤ r) ↦ ?_⟩
  change profit c p v r ≤ profit c p v q
  unfold profit spend shortfall
  rcases lt_or_ge r q with k | k
  · nlinarith [(bounds (c := c) hp r q).2,
      mul_le_mul_of_nonneg_right (hl (h.trans_lt k)) (sub_nonneg.mpr k.le)]
  · nlinarith [(bounds (c := c) hp q r).1, mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr k)]

/-- Consecutive capacities have a common intervening marginal cost. -/
private theorem adjacent (p : I → ℝ) (h : q < r)
    (gap : ∀ i, q < c i → r ≤ c i) : rightCost c p q = leftCost c p r := by
  unfold rightCost leftCost
  apply Finset.sum_congr rfl
  intro i _
  by_cases k : c i ≤ q
  · simp [k, k.trans_lt h]
  · simp [k, not_lt.mpr (gap i (lt_of_not_ge k))]

private theorem slope (hp : ∀ i, 0 ≤ p i) (h : q < r)
    (gap : ∀ i, q < c i → r ≤ c i) (v : ℝ) :
    profit c p v r - profit c p v q = (v - rightCost c p q) * (r - q) := by
  have hgap : ∀ i, 0 < p i → -r < (-c) i → -q ≤ (-c) i := by
    simp only [Pi.neg_apply, neg_lt_neg_iff, neg_le_neg_iff]
    exact fun i _ hi ↦ le_of_not_gt fun hq ↦ hi.not_ge (gap i hq)
  have he := (WeightedShortfall.loss_sub_eq_iff p (-c) hp (neg_le_neg h.le)).2 hgap
  simp only [MathEconLib.Examples.Choice.SerialExpansion.loss_neg, Pi.neg_apply, neg_sub_neg,
    neg_le_neg_iff, Finset.sum_filter] at he
  unfold profit rightCost
  linarith

private theorem previous (c : I → ℝ) (hq : 0 < q) :
    ∃ r ∈ insert (0 : ℝ) (Finset.univ.image c), r < q ∧ ∀ i, r < c i → q ≤ c i := by
  let S := insert (0 : ℝ) (Finset.univ.image c)
  let D := S.filter (· < q)
  have hn : D.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hq⟩⟩
  refine ⟨D.max' hn, (Finset.mem_filter.mp (D.max'_mem hn)).1,
    (Finset.mem_filter.mp (D.max'_mem hn)).2, fun i hi ↦ ?_⟩
  by_contra! k
  exact hi.not_ge (Finset.le_max' D _ (Finset.mem_filter.mpr
    ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ i)), k⟩))

private theorem next_or_last (c : I → ℝ) (q : ℝ) :
    (∀ i, c i ≤ q) ∨ ∃ r ∈ Finset.univ.image c, q < r ∧ ∀ i, q < c i → r ≤ c i := by
  by_cases h : ∀ i, c i ≤ q
  · exact Or.inl h
  push Not at h
  obtain ⟨i, hi⟩ := h
  let D := (Finset.univ.image c).filter (q < ·)
  have hn : D.Nonempty := ⟨c i, Finset.mem_filter.mpr
    ⟨Finset.mem_image_of_mem c (Finset.mem_univ i), hi⟩⟩
  exact Or.inr ⟨D.min' hn, (Finset.mem_filter.mp (D.min'_mem hn)).1,
    (Finset.mem_filter.mp (D.min'_mem hn)).2, fun j hj ↦ Finset.min'_le D _
      (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem c (Finset.mem_univ j), hj⟩)⟩

private theorem nonneg_point (hc : ∀ i, 0 ≤ c i)
    (h : q ∈ insert (0 : ℝ) (Finset.univ.image c)) : 0 ≤ q := by
  rcases Finset.mem_insert.mp h with rfl | h
  · exact le_rfl
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
  exact hc i

private theorem tests (hp : ∀ i, 0 ≤ p i)
    (best : ∀ r ∈ insert (0 : ℝ) (Finset.univ.image c), profit c p v r ≤ profit c p v q)
    (last : (∀ i, c i ≤ q) → v ≤ ∑ i, p i) :
    (0 < q → leftCost c p q ≤ v) ∧ v ≤ rightCost c p q := by
  constructor
  · intro h
    obtain ⟨r, hr, k, g⟩ := previous c h
    rw [← adjacent p k g]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
      (by rw [← slope hp k g v]; exact sub_nonneg.mpr (best r hr)) (sub_pos.mpr k))
  · rcases next_or_last c q with h | ⟨r, hr, k, g⟩
    · simpa [rightCost, h] using last h
    · by_contra! hv
      have hs := slope hp k g v
      have ht := mul_pos (sub_pos.mpr hv) (sub_pos.mpr k)
      rw [← hs] at ht
      exact (best r (Finset.mem_insert_of_mem hr)).not_gt (sub_pos.mp ht)

/-- At zero only the upward comparison matters. Else both one-sided prices bind
the interval of revenues supporting the chosen output. -/
theorem optimal_iff (hc : ∀ i, 0 ≤ c i) (hp : ∀ i, 0 ≤ p i) :
    q ∈ Choice.maximizers (Preference.ofUtility (profit c p v)) (Set.Ici 0) ↔
      0 ≤ q ∧ (0 < q → leftCost c p q ≤ v) ∧ v ≤ rightCost c p q := by
  refine ⟨?_, fun ⟨hq, hl, hr⟩ ↦ optimal_of_bounds hp hq hl hr⟩
  rw [Choice.mem_maximizers_ofUtility]
  rintro ⟨hq, best⟩
  refine ⟨hq, tests hp (fun r hr ↦ best (nonneg_point hc hr)) ?_⟩
  intro h
  have k : q < q + 1 := by linarith
  have hs := slope (c := c) hp k (fun i hi ↦ (hi.not_ge (h i)).elim) v
  have hb : profit c p v (q + 1) ≤ profit c p v q := best (show 0 ≤ q + 1 from
    le_trans hq k.le)
  simp only [rightCost, h, ite_true] at hs
  linarith

/-- A finite search over zero and installed capacities finds an optimum,
including when price equals total expansion cost. -/
theorem exists_breakpoint (hc : ∀ i, 0 ≤ c i) (hp : ∀ i, 0 ≤ p i)
    (hv : v ≤ ∑ i, p i) :
    ∃ q ∈ insert (0 : ℝ) (Finset.univ.image c),
      q ∈ Choice.maximizers (Preference.ofUtility (profit c p v)) (Set.Ici 0) := by
  obtain ⟨q, hq, best⟩ := Finset.exists_max_image (insert (0 : ℝ) (Finset.univ.image c))
    (profit c p v) ⟨0, Finset.mem_insert_self _ _⟩
  have hn := nonneg_point hc hq
  exact ⟨q, hq, (optimal_iff hc hp).mpr ⟨hn, tests hp best (fun _ ↦ hv)⟩⟩

/-- Above the last marginal price profit exceeds any prescribed bound. -/
theorem unbounded (hc : ∀ i, 0 ≤ c i) (hp : ∀ i, 0 ≤ p i)
    (hv : (∑ i, p i) < v) (B : ℝ) : ∃ q : ℝ, 0 ≤ q ∧ B < profit c p v q := by
  let q := max 0 (B / (v - ∑ i, p i)) + 1
  have hq : 0 ≤ q := by unfold q; linarith [le_max_left (0 : ℝ) (B / (v - ∑ i, p i))]
  have h : B < q * (v - ∑ i, p i) := by
    rw [← div_lt_iff₀ (sub_pos.mpr hv)]
    exact (le_max_right _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have hu : (∑ i, p i * max 0 (q - c i)) ≤ (∑ i, p i) * q := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (max_le hq (sub_le_self _ (hc i))) (hp i)
  exact ⟨q, hq, by unfold profit spend shortfall; linarith⟩

/-- Exact existence threshold for a finite profit maximizer. -/
theorem exists_optimal_iff (hc : ∀ i, 0 ≤ c i) (hp : ∀ i, 0 ≤ p i) :
    (Choice.maximizers (Preference.ofUtility (profit c p v)) (Set.Ici 0)).Nonempty ↔
      v ≤ ∑ i, p i := by
  constructor
  · rintro ⟨q, hq⟩
    rw [Choice.mem_maximizers_ofUtility] at hq
    by_contra! h
    obtain ⟨r, hr, hu⟩ := unbounded hc hp h (profit c p v q)
    exact hu.not_ge (hq.2 hr)
  · intro h
    obtain ⟨q, _, hq⟩ := exists_breakpoint hc hp h
    exact ⟨q, hq⟩

/-- The first expansion price exactly matches revenue, so 4.5 is optimal
even though it is neither installed capacity. -/
example : (4.5 : ℝ) ∈ Choice.maximizers (Preference.ofUtility
    (profit (fun i : Bool ↦ if i then 4 else 5) (fun i ↦ if i then 3 else 2) 3))
    (Set.Ici 0) := by
  rw [optimal_iff (by intro i; cases i <;> norm_num) (by intro i; cases i <;> norm_num)]
  norm_num [leftCost, rightCost]

end MathEconLibExamples.ChainThroughput
