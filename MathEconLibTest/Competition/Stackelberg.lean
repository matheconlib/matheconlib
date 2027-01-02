/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Competition.Cournot.Stackelberg
import Mathlib.Tactic

/-! Continuous calibration, global response and boundary controls. -/

@[expose] public noncomputable section

set_option autoImplicit false

open MathEconLib.Competition.Cournot

namespace MathEconLibTest.Competition

/-- The continuum extension of Daniel Lyng's grid calibration:
(6,3) with profits (18,9), rather than grid outcome (7,2). -/
theorem continuum_calibration :
    commitmentQuantity 12 1 0 = 6 ∧ followerResponse 12 1 0 6 = 3 ∧
    commitmentValue 12 1 0 6 = 18 ∧ profit 12 1 0 1 (leaderFollower 6 3) = 9 := by
  norm_num [commitmentQuantity, followerResponse, commitmentValue,
    profit_leaderFollower_left, profit_leaderFollower_right, max_def]

/-- The tested continuation is globally optimal, including beyond
the follower's shutdown threshold. -/
theorem continuum_global :
    (∀ x : ℝ, 0 ≤ x → commitmentValue 12 1 0 x ≤ commitmentValue 12 1 0 6) ∧
    (∀ y : ℝ, 0 ≤ y → profit 12 1 0 1 (leaderFollower 13 y) ≤
      profit 12 1 0 1 (leaderFollower 13 0)) := by
  constructor
  · apply (commitment_best_iff 12 1 0 6 (by norm_num) (by norm_num)).mpr
    norm_num [commitmentQuantity, max_def]
  · apply (follower_best_iff 12 1 0 13 0 (by norm_num) (by norm_num)).mpr
    norm_num [followerResponse, max_def]

/-- Leader gains two, follower loses seven, social surplus gains 3.5. -/
theorem continuum_welfare_profit :
    commitmentValue 12 1 0 (commitmentQuantity 12 1 0) -
      profit 12 1 0 0 (fun _ : Fin 2 => symmetricQuantity 2 12 1 0) = 2 ∧
    profit 12 1 0 1 (fun _ : Fin 2 => symmetricQuantity 2 12 1 0) -
      profit 12 1 0 1 (leaderFollower (commitmentQuantity 12 1 0)
        (followerResponse 12 1 0 (commitmentQuantity 12 1 0))) = 7 ∧
    linearSurplus 12 1 0 (commitmentQuantity 12 1 0 +
      followerResponse 12 1 0 (commitmentQuantity 12 1 0)) -
      linearSurplus 12 1 0 (2 * symmetricQuantity 2 12 1 0) = 7 / 2 := by
  have h := commitment_profit_gaps 12 1 0 (by norm_num) (by norm_num)
  have hw := commitment_welfare_gap 12 1 0 (by norm_num) (by norm_num)
  norm_num at h hw
  exact ⟨h.1,h.2,hw⟩

/-- Shutdown is globally optimal when marginal cost exceeds intercept. -/
theorem shutdown_global :
    ∀ x : ℝ, 0 ≤ x → commitmentValue 1 1 2 x ≤ commitmentValue 1 1 2 0 := by
  apply (commitment_best_iff 1 1 2 0 (by norm_num) (by norm_num)).mpr
  norm_num [commitmentQuantity, max_def]

/-- A truncated price and zero marginal cost allow a second best
response at a commitment beyond the choke point. The native
untruncated payoff instead makes that response strictly worse. -/
theorem truncated_boundary :
    (∀ y : ℝ, 0 ≤ y → y * max 0 (12 - (13 + y)) = 0) ∧
    profit 12 1 0 1 (leaderFollower 13 1) <
      profit 12 1 0 1 (leaderFollower 13 0) := by
  constructor
  · intro y hy
    rw [max_eq_left (show 12 - (13 + y) ≤ 0 by linarith), mul_zero]
  · norm_num [profit_leaderFollower_right]

end MathEconLibTest.Competition
