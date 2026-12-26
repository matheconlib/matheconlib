/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Resources.Extraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rate-constrained mineral extraction

Each date has a separate extraction limit. At an optimum the best discounted margin
with spare capacity, including the zero outside option, supports every date.
The proof constructs this rent from the schedule by testing small feasible transfers.
This extends the fixed-price benchmark. It does not determine market prices.
-/

@[expose] public section

namespace MathEconLibExamples.Extraction.Capped

open MathEconLib MathEconLib.Preferences

variable {T : Type*} [Fintype T] {m c x y : T → ℝ} {s r : ℝ}

/-- Total reserves and date-specific extraction limits. -/
def plans (c : T → ℝ) (s : ℝ) : Set (T → ℝ) :=
  {x | x ∈ feasible s ∧ ∀ i, x i ≤ c i}

/-- An active date earns at least rent, a date with room earns at most rent. -/
def Supports (m c : T → ℝ) (s r : ℝ) (x : T → ℝ) : Prop :=
  0 ≤ r ∧ (0 < r → ∑ i, x i = s) ∧
    (∀ i, 0 < x i → r ≤ m i) ∧ ∀ i, x i < c i → m i ≤ r

/-- Separate the value of extra extraction from the change in timing at rent r. -/
theorem profit_gap (m x y : T → ℝ) (r : ℝ) :
    profit m x - profit m y =
      r * ((∑ i, x i) - ∑ i, y i) + ∑ i, (m i - r) * (x i - y i) := by
  unfold profit
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- A supporting rent verifies the whole plan, including partial output on tied dates. -/
theorem optimal_of_supports (hx : x ∈ plans c s) (h : Supports m c s r x) :
    x ∈ Choice.maximizers (Preference.ofUtility (profit m)) (plans c s) := by
  rw [Choice.mem_maximizers_ofUtility]
  refine ⟨hx, fun y hy ↦ ?_⟩
  change profit m y ≤ profit m x
  rw [← sub_nonneg, profit_gap m x y r]
  apply add_nonneg
  · rcases h.1.eq_or_lt with hz | hp
    · rw [← hz, zero_mul]
    · rw [h.2.1 hp]
      exact mul_nonneg h.1 (sub_nonneg.mpr hy.1.2)
  · refine Finset.sum_nonneg fun i _ ↦ ?_
    rcases lt_or_ge (x i) (y i) with hi | hi
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (h.2.2.2 i (hi.trans_le (hy.2 i)))) (sub_nonpos.mpr hi.le)
    · rcases hi.eq_or_lt with he | he
      · rw [he, sub_self, mul_zero]
      · exact mul_nonneg (sub_nonneg.mpr (h.2.2.1 i ((hy.1.1 i).trans_lt he)))
          (sub_nonneg.mpr hi)

private theorem transfer
    (h : x ∈ Choice.maximizers (Preference.ofUtility (profit m)) (plans c s))
    (i j : T) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hi : a ≤ x i)
    (hj : x j + b ≤ c j) (hs : (∑ t, x t) - a + b ≤ s) : m j * b ≤ m i * a := by
  classical
  rw [Choice.mem_maximizers_ofUtility] at h
  let y := fun t ↦ x t - (if t = i then a else 0) + (if t = j then b else 0)
  have hy : y ∈ plans c s := by
    refine ⟨⟨fun t ↦ ?_, ?_⟩, fun t ↦ ?_⟩
    · apply add_nonneg
      · apply sub_nonneg.mpr
        split
        · subst t; exact hi
        · exact h.1.1.1 t
      · split <;> simp [hb]
    · simpa [y, Finset.sum_add_distrib, Finset.sum_sub_distrib] using hs
    · unfold y
      have hn : 0 ≤ (if t = i then a else 0) := by split <;> simp [ha]
      apply le_trans (add_le_add (sub_le_self _ hn) le_rfl)
      split
      · subst t; exact hj
      · simpa using h.1.2 t
  have hp : profit m y ≤ profit m x := h.2 hy
  simp only [profit, y, mul_add, mul_sub, mul_ite, mul_zero, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hp
  linarith only [hp]

/-- The rent can be chosen as zero or the margin of a date with spare capacity. -/
theorem exists_supporting_rent
    (h : x ∈ Choice.maximizers (Preference.ofUtility (profit m)) (plans c s)) :
    ∃ r, Supports m c s r x ∧ (r = 0 ∨ ∃ j, x j < c j ∧ m j = r) := by
  classical
  have hx := (Choice.mem_maximizers_ofUtility _).mp h |>.1
  obtain ⟨r, hr, hu, he⟩ := exists_rent (fun t ↦ if x t < c t then m t else 0)
  have ha : r = 0 ∨ ∃ j, x j < c j ∧ m j = r := by
    rcases he with hz | ⟨j, hj⟩
    · exact .inl hz
    · split at hj
      · exact .inr ⟨j, by assumption, hj⟩
      · exact .inl hj.symm
  refine ⟨r, ⟨hr, fun hp ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ by simpa [hi] using hu i⟩, ha⟩
  · apply hx.1.2.eq_of_not_lt
    intro hs
    obtain ⟨j, hj, heq⟩ := ha.resolve_left hp.ne'
    let b := min (s - ∑ t, x t) (c j - x j)
    have hb : 0 < b := lt_min (sub_pos.mpr hs) (sub_pos.mpr hj)
    have h₁ : b ≤ s - ∑ t, x t := min_le_left _ _
    have h₂ : b ≤ c j - x j := min_le_right _ _
    have ht := transfer h j j (a := 0) le_rfl hb.le (hx.1.1 j)
      (by linarith only [h₂]) (by linarith only [h₁])
    rw [mul_zero, heq] at ht
    exact (mul_pos hp hb).not_ge ht
  · rcases ha with hz | ⟨j, hj, heq⟩
    · have ht := transfer h i i hi.le (b := 0) le_rfl le_rfl
        (by simpa using hx.2 i) (by simpa using (sub_le_self _ hi.le).trans hx.1.2)
      rw [hz]
      exact le_of_mul_le_mul_right (by simpa using ht) hi
    · let b := min (x i) (c j - x j)
      have hb : 0 < b := lt_min hi (sub_pos.mpr hj)
      have h₂ : b ≤ c j - x j := min_le_right _ _
      have ht := transfer h i j hb.le hb.le (min_le_left _ _)
        (by linarith only [h₂]) (by simpa using hx.1.2)
      rw [← heq]
      exact le_of_mul_le_mul_right ht hb

/-- A feasible schedule is optimal exactly when some nonnegative rent supports it. -/
theorem mem_maximizers_iff :
    x ∈ Choice.maximizers (Preference.ofUtility (profit m)) (plans c s) ↔
      x ∈ plans c s ∧ ∃ r, Supports m c s r x := by
  constructor
  · intro h
    obtain ⟨r, hr, _⟩ := exists_supporting_rent h
    exact ⟨((Choice.mem_maximizers_ofUtility _).mp h).1, r, hr⟩
  · rintro ⟨hx, r, hr⟩
    exact optimal_of_supports hx hr

/-- Among all rents supporting the plan, the outside option or a spare date
pins down the least one. The rent need not be unique at a capacity boundary. -/
theorem exists_least_rent
    (h : x ∈ Choice.maximizers (Preference.ofUtility (profit m)) (plans c s)) :
    ∃ r, IsLeast {p | Supports m c s p x} r := by
  obtain ⟨r, hr, ha⟩ := exists_supporting_rent h
  refine ⟨r, hr, fun p hp ↦ ?_⟩
  rcases ha with hz | ⟨j, hj, he⟩
  · exact hz.trans_le hp.1
  · exact he.symm.trans_le (hp.2.2.2 j hj)

/-- The capped date earns 9 while the marginal date earns 5. Both operate. -/
example : (fun t : Bool ↦ if t then (2 : ℝ) else 1) ∈ Choice.maximizers
    (Preference.ofUtility (profit fun t ↦ if t then 9 else 5))
    (plans (fun t ↦ if t then 2 else 4) 3) := by
  apply optimal_of_supports (r := 5)
  · norm_num [plans, feasible, Bool.forall_bool,
      show (Finset.univ : Finset Bool) = {true, false} by decide]
  · norm_num [Supports, Bool.forall_bool,
      show (Finset.univ : Finset Bool) = {true, false} by decide]

/-- A zero cap blocks a profitable date. Remaining stock can be left underground. -/
example : (0 : Unit → ℝ) ∈ Choice.maximizers (Preference.ofUtility (profit fun _ ↦ 9))
    (plans (fun _ ↦ 0) 3) := by
  apply optimal_of_supports (r := 0) <;> norm_num [plans, feasible, Supports]

end MathEconLibExamples.Extraction.Capped
