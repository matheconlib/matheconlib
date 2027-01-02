/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The price of scarce human review

A principal sees a report before delegating a task to an agent. The report law is `d`.
The conditional expected payoff gain from human review over immediate execution is `g s`,
net of review costs. One review consumes one slot. A policy specifies review probabilities
by report. The budget bounds expected use per task, so a realized batch can exceed it.

* `exists_clearing` finds a nonnegative price and a common tie probability for every
  nonnegative budget. Unused capacity is allowed when the price is zero.
* `gap_eq` separates unspent capacity at its shadow price from mistakes at that price.
* `exists_optimal` supplies an optimal policy and a supporting line for all budgets.

For equally frequent reports with gains 8 and 2, a budget of 5/8 buys certain review of
the first report and review with probability 1/4 of the second. The price is 2.
A supporting price need not be unique at a corner.

Related background on knapsack problems is G. B. Dantzig (1957), “Discrete-Variable
Extremum Problems,” Operations Research 5(2), 266–288. Here probabilities are divisible.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Decision.ReviewCapacity

variable {S : Type*} [Fintype S] (d : FinDist S) (g : S → ℝ)

/-- Review above the price and use probability `t` at the price. -/
noncomputable def threshold (p t : ℝ) (s : S) : ℝ :=
  if p < g s then 1 else if g s < p then 0 else t

omit [Fintype S] in
/-- Every tie probability in the unit interval gives valid review probabilities. -/
theorem threshold_mem (p : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (s : S) :
    threshold g p t s ∈ Set.Icc (0 : ℝ) 1 := by
  unfold threshold
  split
  · simp
  · split
    · simp
    · exact ht

private theorem load_eq (p t : ℝ) :
    d.expect (threshold g p t) = d.expect (threshold g p 0) +
      t * (d.expect (threshold g p 1) - d.expect (threshold g p 0)) := by
  have h : threshold g p t =
      threshold g p 0 + t • (fun s ↦ threshold g p 1 s - threshold g p 0 s) := by
    funext s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, threshold]
    split
    · simp
    · split <;> simp
  rw [h, FinDist.expect_add, FinDist.expect_smul, FinDist.expect_sub, smul_eq_mul]

/-- If strict demand exceeds the budget, its lowest gain has excess weak demand. -/
private theorem higher_price {B p : ℝ} (hB : 0 ≤ B)
    (h : B < d.expect (threshold g p 0)) :
    ∃ s, p < g s ∧ B < d.expect (threshold g (g s) 1) := by
  let A := Finset.univ.filter fun s ↦ p < g s
  have hn : A.Nonempty := by
    by_contra he
    have hz : threshold g p 0 = fun _ ↦ 0 := by
      funext s
      have hs : ¬p < g s := fun hs ↦ he ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
      simp [threshold, hs]
    rw [hz, FinDist.expect_const] at h
    exact (not_lt_of_ge hB) h
  obtain ⟨s, hs, hm⟩ := A.exists_min_image g hn
  refine ⟨s, (Finset.mem_filter.mp hs).2, h.trans_le (d.expect_mono _ _ ?_)⟩
  intro a
  by_cases ha : p < g a
  · have hsa := hm a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
    simp [threshold, ha, not_lt_of_ge hsa]
  · have hz : threshold g p 0 a = 0 := by simp [threshold, ha]
    rw [hz]
    exact (threshold_mem g (g s) (show (1 : ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one, le_rfl⟩) a).1

/-- There is a feasible cutoff policy with complementary slackness. Select the highest
positive gain with excess weak demand, then interpolate only on its tie class. -/
theorem exists_clearing {B : ℝ} (hB : 0 ≤ B) :
    ∃ p t : ℝ, 0 ≤ p ∧ t ∈ Set.Icc (0 : ℝ) 1 ∧
      d.expect (threshold g p t) ≤ B ∧ p * (B - d.expect (threshold g p t)) = 0 := by
  rcases le_or_gt (d.expect (threshold g 0 0)) B with h | h
  · exact ⟨0, 0, le_rfl, ⟨le_rfl, zero_le_one⟩, h, zero_mul _⟩
  let A := Finset.univ.filter fun s ↦ 0 < g s ∧ B < d.expect (threshold g (g s) 1)
  obtain ⟨a, ha⟩ := higher_price d g hB h
  obtain ⟨s, hs, hm⟩ := A.exists_max_image g
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  obtain ⟨hp, hi⟩ := (Finset.mem_filter.mp hs).2
  have lo : d.expect (threshold g (g s) 0) ≤ B := by
    apply le_of_not_gt
    intro hover
    obtain ⟨b, hb, he⟩ := higher_price d g hB hover
    exact (not_lt_of_ge (hm b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.trans hb, he⟩))) hb
  let L := d.expect (threshold g (g s) 0)
  let H := d.expect (threshold g (g s) 1)
  have hd : 0 < H - L := sub_pos.mpr (lo.trans_lt hi)
  let t := (B - L) / (H - L)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr lo) hd.le,
      (div_le_one hd).mpr (sub_le_sub hi.le le_rfl)⟩
  have he : d.expect (threshold g (g s) t) = B := by
    rw [load_eq]
    change L + (B - L) / (H - L) * (H - L) = B
    rw [div_mul_cancel₀ _ hd.ne']
    ring
  exact ⟨g s, t, hp.le, ht, he.le, by rw [he, sub_self, mul_zero]⟩

/-- Expected net benefit over executing every task immediately. -/
noncomputable def value (r : S → ℝ) : ℝ := d.expect (fun s ↦ r s * g s)

private theorem net_eq (p : ℝ) (r : S → ℝ) :
    d.expect (fun s ↦ r s * (g s - p)) = value d g r - p * d.expect r := by
  have h : (fun s ↦ r s * (g s - p)) = fun s ↦ r s * g s - (p • r) s := by
    funext s
    rw [Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, FinDist.expect_sub, FinDist.expect_smul, smul_eq_mul]
  rfl

/-- Exact payoff loss of any competing policy. For feasible probabilities and budget,
both terms on the right are nonnegative when the price is nonnegative. -/
theorem gap_eq {B p t : ℝ} (hclear : p * (B - d.expect (threshold g p t)) = 0)
    (q : S → ℝ) :
    value d g (threshold g p t) - value d g q =
      p * (B - d.expect q) + d.expect (fun s ↦ max (g s - p) 0 - q s * (g s - p)) := by
  have h : (fun s ↦ max (g s - p) 0) = fun s ↦ threshold g p t s * (g s - p) := by
    funext s
    unfold threshold
    rcases lt_trichotomy p (g s) with h | h | h
    · rw [ite_eq_left h, max_eq_left (sub_nonneg.mpr h.le), one_mul]
    · rw [h, sub_self, mul_zero, max_self]
    · rw [ite_eq_right (not_lt_of_ge h.le), ite_eq_left h,
        max_eq_right (sub_nonpos.mpr h.le), zero_mul]
  rw [FinDist.expect_sub, h, net_eq, net_eq]
  linarith

/-- A clearing cutoff supports value at every alternative budget. In particular the price
times extra capacity bounds the benefit of expanding the review team. -/
theorem supporting_bound {B p t : ℝ} (hp : 0 ≤ p)
    (hclear : p * (B - d.expect (threshold g p t)) = 0)
    {C : ℝ} (q : S → ℝ) (hq : ∀ s, q s ∈ Set.Icc (0 : ℝ) 1) (hc : d.expect q ≤ C) :
    value d g q ≤ value d g (threshold g p t) + p * (C - B) := by
  have hn : 0 ≤ d.expect (fun s ↦ max (g s - p) 0 - q s * (g s - p)) := by
    apply d.expect_nonneg
    intro s
    apply sub_nonneg.mpr
    rcases le_total (g s - p) 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos (hq s).1 h).trans (le_max_right _ _)
    · exact (mul_le_of_le_one_left h (hq s).2).trans (le_max_left _ _)
  linarith [gap_eq d g hclear q, mul_le_mul_of_nonneg_left hc hp]

/-- Every nonnegative budget admits an optimal review policy and a nonnegative supporting
price. The last inequality covers expansions and contractions, including zero capacity. -/
theorem exists_optimal {B : ℝ} (hB : 0 ≤ B) :
    ∃ p t : ℝ, 0 ≤ p ∧ t ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ s, threshold g p t s ∈ Set.Icc (0 : ℝ) 1) ∧
      d.expect (threshold g p t) ≤ B ∧ p * (B - d.expect (threshold g p t)) = 0 ∧
      (∀ q : S → ℝ, (∀ s, q s ∈ Set.Icc (0 : ℝ) 1) → d.expect q ≤ B →
        value d g q ≤ value d g (threshold g p t)) ∧
      ∀ (C : ℝ) (q : S → ℝ), (∀ s, q s ∈ Set.Icc (0 : ℝ) 1) → d.expect q ≤ C →
        value d g q ≤ value d g (threshold g p t) + p * (C - B) := by
  obtain ⟨p, t, hp, ht, hb, he⟩ := exists_clearing d g hB
  refine ⟨p, t, hp, ht, threshold_mem g p ht, hb, he, ?_, fun _ ↦ supporting_bound d g hp he⟩
  intro q hq hc
  simpa only [sub_self, mul_zero, add_zero] using supporting_bound d g hp he q hq hc

end MathEconLib.Decision.ReviewCapacity
