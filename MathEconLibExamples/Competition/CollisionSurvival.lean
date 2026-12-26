/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Collision survival and intervention timing

A fragment clears or produces two descendants with probability p of the split.
Conditional on a split, the two descendant lines evolve independently. The
recursion below specifies the probability of at least one active line at a
finite horizon. We characterize its greatest uniform lower bound directly.
There is no sample-space construction or physical calibration.

A planner can try once on the parent before the split or on each child after
a split. Each attempt independently succeeds with probability q. The loss
is paid once if any line survives, regardless of the number of fragments.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Competition.CollisionSurvival

variable (p : ℝ)

/-- At least one of two independent lines survives, conditional on a split. -/
def step (s : ℝ) : ℝ := p * (1 - (1 - s) ^ 2)

/-- Survival through n generations from one active fragment. -/
def survival : ℕ → ℝ
  | 0 => 1
  | n + 1 => step p (survival n)

theorem bounds (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ) :
    0 ≤ survival p n ∧ survival p n ≤ 1 := by
  induction n with
  | zero => norm_num [survival]
  | succ n ih =>
    rw [survival, step]
    exact ⟨mul_nonneg hp (by nlinarith [ih.1, ih.2]),
      (mul_le_of_le_one_right hp (sub_le_self _ (sq_nonneg _))).trans hp'⟩

/-- A positive survival floor is sustainable exactly when a single step at
that floor replaces it. The converse includes the critical case. -/
theorem floor_iff (hp : 0 ≤ p) (hp' : p ≤ 1) {a : ℝ} (ha : 0 < a) :
    (∀ n, a ≤ survival p n) ↔ p * a ≤ 2 * p - 1 := by
  constructor
  · intro h
    by_contra! he
    let d := a * (p * a - (2 * p - 1))
    have hd : 0 < d := mul_pos ha (sub_pos.mpr he)
    have drop (n : ℕ) : survival p n + n * d ≤ 1 := by
      induction n with
      | zero => simp [survival]
      | succ n ih =>
        have hm := mul_le_mul (h n)
          (show p * a - (2 * p - 1) ≤ p * survival p n - (2 * p - 1) by
            linarith [mul_le_mul_of_nonneg_left (h n) hp])
          (sub_nonneg.mpr he.le) (ha.le.trans (h n))
        rw [survival, step, Nat.cast_succ]
        unfold d at ih ⊢
        linarith only [hm, ih]
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / d)
    linarith [drop n, h n, (div_lt_iff₀ hd).mp hn]
  · intro h
    have ha' : a ≤ 1 := by
      by_contra! hlt
      have hpos : 0 < p := by linarith [mul_nonneg hp ha.le]
      linarith [mul_lt_mul_of_pos_left hlt hpos]
    intro n
    induction n with
    | zero => exact ha'
    | succ n ih =>
      have h1 := (bounds p hp hp' n).2
      have hm := mul_nonneg hp (mul_nonneg (sub_nonneg.mpr ih)
        (show 0 ≤ 2 - survival p n - a by linarith))
      rw [survival, step]
      linarith [mul_nonneg ha.le (sub_nonneg.mpr h)]

/-- A positive lower bound at every horizon exists exactly above one half. -/
theorem persistent_iff (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (∃ a : ℝ, 0 < a ∧ ∀ n, a ≤ survival p n) ↔ 1 / 2 < p := by
  constructor
  · rintro ⟨a, ha, h⟩
    have hb := (floor_iff p hp hp' ha).mp h
    have hpos : 0 < p := by
      by_contra! hz
      linarith [mul_nonneg hp ha.le]
    linarith [mul_pos hpos ha]
  · intro h
    have hpos : 0 < p := by linarith
    have ha : 0 < (2 * p - 1) / p := div_pos (by linarith) hpos
    exact ⟨_, ha, (floor_iff p hp hp' ha).2 (by rw [mul_div_cancel₀ _ hpos.ne'])⟩

/-- The largest positive floor is attained, including at certain splitting. -/
theorem sharp_floor (hp : 1 / 2 < p) (hp' : p ≤ 1) :
    IsGreatest {a : ℝ | ∀ n, a ≤ survival p n} ((2 * p - 1) / p) := by
  have h : 0 < p := by linarith
  have ha : 0 < (2 * p - 1) / p := div_pos (by linarith) h
  refine ⟨(floor_iff p h.le hp' ha).2 (by rw [mul_div_cancel₀ _ h.ne']), ?_⟩
  intro b hb
  rcases le_or_gt b 0 with he | he
  · exact he.trans ha.le
  · rw [le_div_iff₀ h, mul_comm]
    exact (floor_iff p h.le hp' he).mp hb

/-- Survival falls with the horizon. -/
theorem decreasing (hp : 0 ≤ p) (hp' : p ≤ 1) : Antitone (survival p) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero => exact (bounds p hp hp' 1).2
  | succ n ih =>
    have h := (bounds p hp hp' n).2
    have hm := mul_nonneg hp (mul_nonneg (sub_nonneg.mpr ih)
      (show 0 ≤ 2 - survival p n - survival p (n + 1) by linarith))
    change step p (survival p (n + 1)) ≤ step p (survival p n)
    unfold step
    linarith

/-- At and below criticality every positive risk tolerance is eventually met. -/
theorem extinction (hp : 0 ≤ p) (hc : p ≤ 1 / 2) {ε : ℝ} (he : 0 < ε) :
    ∃ n, ∀ m ≥ n, survival p m < ε := by
  have hp' : p ≤ 1 := by linarith
  have hn : ¬ ∀ n, ε ≤ survival p n := fun h ↦
    (not_lt.mpr hc) ((persistent_iff p hp hp').mp ⟨ε, he, h⟩)
  rw [not_forall] at hn
  obtain ⟨n, h⟩ := hn
  exact ⟨n, fun _ hm ↦ lt_of_le_of_lt (decreasing p hp hp' hm) (lt_of_not_ge h)⟩

variable (q c δ loss s : ℝ)

/-- One immediate attempt. Loss is already valued in present units. -/
def early : ℝ := c + loss * ((1 - q) * step p s)

/-- Two attempts only on a split. Only the later attempt costs need discounting. -/
def late : ℝ := 2 * p * δ * c + loss * step p ((1 - q) * s)

/-- Exact difference in expected bills. The common parent creates an extra
benefit from early removal when loss depends on any surviving descendant. -/
theorem timing_gap :
    late p q c δ loss s - early p q c loss s =
      (2 * p * δ - 1) * c + loss * p * q * (1 - q) * s ^ 2 := by
  unfold late early step
  ring

/-- No division by a success probability, so ties and endpoint cases are covered. -/
theorem early_iff :
    early p q c loss s < late p q c δ loss s ↔
      (1 - 2 * p * δ) * c < loss * p * q * (1 - q) * s ^ 2 := by
  constructor <;> intro h <;> linarith [timing_gap p q c δ loss s]

/-- At the critical probability there is no persistent floor, but at a finite
horizon early intervention still pays even with a discounted later bill. -/
theorem critical_example :
    ¬ (∃ a : ℝ, 0 < a ∧ ∀ n, a ≤ survival (1 / 2) n) ∧
    early (1 / 2) (1 / 2) 1 32 (survival (1 / 2) 1) <
      late (1 / 2) (1 / 2) 1 (1 / 2) 32 (survival (1 / 2) 1) := by
  rw [persistent_iff _ (by norm_num) (by norm_num), early_iff]
  norm_num [survival, step]

end MathEconLibExamples.Competition.CollisionSurvival
