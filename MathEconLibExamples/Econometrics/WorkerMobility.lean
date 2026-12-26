/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Identifying a common mobility cost from stays and moves

A worker compares staying with moving at a fixed nonnegative cost. Observed gains
from moving are measured before that cost. Each choice can sacrifice up to ε in
payoff. A stay bounds cost from below and a move bounds it from above.

We assume both groups have attained extrema. The smallest common tolerance has
two possible sources, a move at a loss and a reversal between a stay and a move.
A cost estimate cannot identify the cause of restricted mobility (issue #1267).
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.WorkerMobility

/-- Observed pre-cost gains at stays and moves are consistent with a common
nonnegative cost and a nonnegative payoff tolerance. Either choice can win a tie. -/
def Fits (stays moves : Set ℝ) (ε cost : ℝ) : Prop :=
  0 ≤ ε ∧ 0 ≤ cost ∧ (∀ s ∈ stays, s - cost ≤ ε) ∧ ∀ m ∈ moves, cost - m ≤ ε

variable {stays moves : Set ℝ} {s m ε cost : ℝ}

/-- The highest declined gain and the lowest accepted gain suffice. -/
theorem fits_iff (hs : IsGreatest stays s) (hm : IsLeast moves m) :
    Fits stays moves ε cost ↔ 0 ≤ ε ∧ cost ∈ Set.Icc (max 0 (s - ε)) (m + ε) := by
  constructor
  · rintro ⟨he, hc, hstay, hmove⟩
    refine ⟨he, max_le hc ?_, ?_⟩
    · linarith only [hstay s hs.1]
    · linarith only [hmove m hm.1]
  · rintro ⟨he, hl, hu⟩
    obtain ⟨hc, h⟩ := max_le_iff.mp hl
    refine ⟨he, hc, ?_, ?_⟩
    · intro x hx
      linarith only [hs.2 hx, h]
    · intro x hx
      linarith only [hm.2 hx, hu]

/-- A loss-making move needs its entire loss covered. A reversal spreads the
gap across the two observations. The larger requirement binds. -/
theorem exists_cost_iff (hs : IsGreatest stays s) (hm : IsLeast moves m) :
    (∃ c, Fits stays moves ε c) ↔ max 0 (max (-m) ((s - m) / 2)) ≤ ε := by
  rw [max_le_iff, max_le_iff]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨he, hl, hu⟩ := (fits_iff hs hm).mp hc
    obtain ⟨h0, h1⟩ := max_le_iff.mp hl
    exact ⟨he, by linarith, by linarith⟩
  · rintro ⟨he, h0, h1⟩
    exact ⟨m + ε, (fits_iff hs hm).mpr ⟨he, max_le (by linarith) (by linarith), le_rfl⟩⟩

/-- At the least tolerance the compatible cost is unique exactly when the
lowest accepted gain does not strictly exceed both zero and the highest declined gain. -/
theorem unique_at_minimum_iff (hs : IsGreatest stays s) (hm : IsLeast moves m) :
    let e := max 0 (max (-m) ((s - m) / 2))
    (∃! c, Fits stays moves e c) ↔ m ≤ max 0 s := by
  let e := max 0 (max (-m) ((s - m) / 2))
  have he : 0 ≤ e := le_max_left _ _
  obtain ⟨c, hc⟩ := (exists_cost_iff (ε := e) hs hm).mpr le_rfl
  obtain ⟨_, hl, hu⟩ := (fits_iff hs hm).mp hc
  have hle := hl.trans hu
  constructor
  · rintro ⟨w, _, hw⟩
    have h := (hw _ ((fits_iff hs hm).mpr ⟨he, le_rfl, hle⟩)).trans
      (hw _ ((fits_iff hs hm).mpr ⟨he, hle, le_rfl⟩)).symm
    exact le_trans (by linarith only [he, h] : m ≤ max 0 (s - e))
      (max_le_max le_rfl (sub_le_self _ he))
  · intro h
    have eq : m + e ≤ max 0 (s - e) := by
      unfold e
      rcases max_choice (0 : ℝ) (max (-m) ((s - m) / 2)) with h0 | h0
      · rw [h0, add_zero, sub_zero]
        exact h
      · rw [h0]
        rcases max_choice (-m) ((s - m) / 2) with h1 | h1
        · rw [h1, add_neg_cancel]
          exact le_max_left _ _
        · rw [h1]
          exact le_max_of_le_right (by linarith)
    refine ⟨c, hc, fun y hy => ?_⟩
    obtain ⟨_, yl, yu⟩ := (fits_iff hs hm).mp hy
    exact le_antisymm (yu.trans (eq.trans hl)) (hu.trans (eq.trans yl))

end MathEconLib.Examples.Econometrics.WorkerMobility
