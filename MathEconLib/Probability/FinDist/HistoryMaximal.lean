/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.Probability.FinDist.HistoryVariance
public import MathEconLib.Probability.FinDist.ConditionalOn

/-!
# A maximal inequality for centered finite history processes

Stop the cumulative sum at the first prefix reaching the threshold in norm.
The stopped increments remain centered because the decision to include the next
increment uses only the current prefix. They cannot increase the expected
energy, and on a crossing the stopped terminal norm remains above the threshold.
-/

@[expose] public noncomputable section

namespace MathEconLib.Probability.FinDist.History

variable {A E : Type*} [NormedAddCommGroup E]

/-- A crossing at any prefix through the horizon, including the final history. -/
def reaches (f : ∀ n, History A n → A → E) (b : ℝ) (T : ℕ) : Set (History A T) :=
  {h | ∃ (t : ℕ) (ht : t ≤ T), b ≤ ‖cumulative f t (takePrefix ht h)‖}

/-- A crossing on an extended history occurred earlier or at its last prefix. -/
theorem reaches_succ (f : ∀ n, History A n → A → E) (b : ℝ)
    (n : ℕ) (h : History A n) (a : A) :
    (h, a) ∈ reaches f b (n + 1) ↔ h ∈ reaches f b n ∨ b ≤ ‖cumulative f (n + 1) (h, a)‖ := by
  constructor
  · rintro ⟨t, ht, hcross⟩
    by_cases hs : t ≤ n
    · exact Or.inl ⟨t, hs, by rwa [takePrefix_succ hs h a] at hcross⟩
    · have he : t = n + 1 := by omega
      subst t
      exact Or.inr (by simpa only [takePrefix_self] using hcross)
  · rintro (⟨t, ht, hcross⟩ | hcross)
    · exact ⟨t, ht.trans (Nat.le_succ n), by rwa [takePrefix_succ ht h a]⟩
    · exact ⟨n + 1, le_rfl, by rwa [takePrefix_self]⟩

open Classical in
/-- Keep the increment that first reaches the threshold and discard all later increments. -/
def stopAt (f : ∀ n, History A n → A → E) (b : ℝ)
    (n : ℕ) (h : History A n) : A → E :=
  if h ∈ reaches f b n then fun _ ↦ 0 else f n h

private theorem stopped_spec (f : ∀ n, History A n → A → E) (b : ℝ)
    (T : ℕ) (h : History A T) :
    (h ∈ reaches f b T → b ≤ ‖cumulative (stopAt f b) T h‖) ∧
      (h ∉ reaches f b T → cumulative (stopAt f b) T h = cumulative f T h) := by
  classical
  induction T with
  | zero =>
    refine ⟨?_, fun _ ↦ rfl⟩
    rintro ⟨t, ht, hcross⟩
    obtain rfl := Nat.eq_zero_of_le_zero ht
    exact hcross
  | succ n ih =>
    obtain ⟨h, a⟩ := h
    obtain ⟨hc, he⟩ := ih h
    by_cases hp : h ∈ reaches f b n
    · refine ⟨fun _ ↦ ?_, fun hnc ↦ (hnc ((reaches_succ f b n h a).mpr (Or.inl hp))).elim⟩
      simpa only [cumulative, stopAt, ite_eq_left hp, add_zero] using hc hp
    · have eq : cumulative (stopAt f b) (n + 1) (h, a) = cumulative f (n + 1) (h, a) := by
        simp only [cumulative, stopAt, ite_eq_right hp, he hp]
      exact ⟨fun hh ↦ eq.symm ▸ ((reaches_succ f b n h a).mp hh).resolve_left hp, fun _ ↦ eq⟩

variable [Fintype A] [InnerProductSpace ℝ E]

open Classical in
/-- The probability that the norm ever reaches `b > 0` by time `T` is at most
the terminal second moment divided by `b²`. Centering is conditional on
positive-mass prefixes. At horizon zero the initial sum is zero. -/
theorem probEvent_reaches_le (k : Kernel A) (f : ∀ n, History A n → A → E)
    (hmean : ∀ n h, h ∈ (law k n).support → (k n h).expect (f n h) = 0)
    {b : ℝ} (hb : 0 < b) (T : ℕ) :
    (law k T).probEvent (reaches f b T) ≤
      (law k T).expect (fun h ↦ ‖cumulative f T h‖ ^ 2) / b ^ 2 := by
  classical
  apply (le_div_iff₀ (sq_pos_of_pos hb)).2
  calc
    _ ≤ (law k T).expect (fun h ↦ ‖cumulative (stopAt f b) T h‖ ^ 2) := by
      rw [probEvent_eq_sum_ite, Finset.sum_mul, expect_eq_sum]
      apply Finset.sum_le_sum
      intro h _
      rw [smul_eq_mul]
      split_ifs with hh
      · exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hb.le ((stopped_spec f b T h).1 hh) 2) ((law k T).nonneg h)
      · rw [zero_mul]
        exact mul_nonneg ((law k T).nonneg h) (sq_nonneg _)
    _ ≤ _ := by
      rw [expect_norm_cumulative_sq_eq_sum k f hmean T]
      apply expect_norm_cumulative_sq_le_budget (f := stopAt f b)
      · intro n h hh
        by_cases hp : h ∈ reaches f b n
        · simp only [stopAt, ite_eq_left hp, expect_const]
        · simpa only [stopAt, ite_eq_right hp] using hmean n h hh
      · intro n _ h _
        by_cases hp : h ∈ reaches f b n
        · simpa only [stopAt, ite_eq_left hp, norm_zero, zero_pow (by decide : 2 ≠ 0), expect_const]
            using (k n h).expect_nonneg (fun a ↦ ‖f n h a‖ ^ 2) (fun _ ↦ sq_nonneg _)
        · simp only [stopAt, ite_eq_right hp, le_refl]

end MathEconLib.Probability.FinDist.History
