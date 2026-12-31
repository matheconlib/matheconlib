/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Competition.Cournot.Linear
import Mathlib.Tactic

/-!
# Continuous Stackelberg duopoly

The leader commits to a nonnegative real output and the follower
observes the commitment and optimizes over nonnegative real outputs.
The payoff is exactly the native Cournot untruncated linear payoff.
We certify the best continuation at every commitment, including shutdown,
and then the leader's globally optimal commitment. This is a model-specific
backward optimization certificate, not a new extensive-form API.

Daniel Lyng's finite-grid Stackelberg example in Econlib at
d7bd9477476cade1c6695c8891746048ceddc52f motivates the comparison.
That source explicitly distinguishes its grid game from the continuum.
See also MathEconLib roadmap #193 milestone 8; upstream design agreement
is outstanding. Classical results, no priority claim.

The main theorem uses untruncated inverse demand. If price is truncated
to zero, zero marginal cost allows additional zero-profit responses off
the equilibrium path; the example below tests why this model distinction
matters.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathEconLib.Competition.Cournot

/-- The native two-firm profile, leader first. -/
def leaderFollower (x y : ℝ) : Fin 2 → ℝ := fun i => if i = 0 then x else y

theorem profit_leaderFollower_left (a b k x y : ℝ) :
    profit a b k 0 (leaderFollower x y) = x * (a - b * (x + y) - k) := by
  simp [profit, leaderFollower, Fin.sum_univ_two]

theorem profit_leaderFollower_right (a b k x y : ℝ) :
    profit a b k 1 (leaderFollower x y) = y * (a - b * (x + y) - k) := by
  simp [profit, leaderFollower, Fin.sum_univ_two]

/-- Unique nonnegative follower response under the native untruncated price. -/
def followerResponse (a b k x : ℝ) : ℝ :=
  max 0 ((a - k - b * x) / (2 * b))

theorem followerResponse_nonneg (a b k x : ℝ) :
    0 ≤ followerResponse a b k x := by
  unfold followerResponse
  exact le_max_left _ _

theorem followerResponse_active (a b k x : ℝ) (hb : 0 < b)
    (hx : 0 ≤ a - k - b * x) :
    2 * b * followerResponse a b k x = a - k - b * x := by
  rw [followerResponse, max_eq_right (div_nonneg hx (by positivity))]
  field_simp [hb.ne']

theorem followerResponse_inactive (a b k x : ℝ) (hb : 0 < b)
    (hx : a - k - b * x ≤ 0) :
    followerResponse a b k x = 0 :=
  max_eq_left (div_nonpos_of_nonpos_of_nonneg hx (by positivity))

/-- In the active regime, the exact deviation loss equals a square. -/
theorem follower_gap_active (a b k x y : ℝ) (hb : 0 < b)
    (hx : 0 ≤ a - k - b * x) :
    profit a b k 1 (leaderFollower x (followerResponse a b k x)) -
      profit a b k 1 (leaderFollower x y) =
        b * (y - followerResponse a b k x) ^ 2 := by
  have h := followerResponse_active a b k x hb hx
  simp only [profit_leaderFollower_right]
  linear_combination (y - followerResponse a b k x) * h

/-- In the inactive regime, increasing output pays a nonnegative
linear tariff in addition to the quadratic output loss. -/
theorem follower_gap_inactive (a b k x y : ℝ) (hb : 0 < b)
    (hx : a - k - b * x ≤ 0) :
    profit a b k 1 (leaderFollower x (followerResponse a b k x)) -
      profit a b k 1 (leaderFollower x y) =
        b * y ^ 2 + (k + b * x - a) * y := by
  rw [followerResponse_inactive a b k x hb hx]
  simp only [profit_leaderFollower_right]
  ring

/-- Strict follower superiority at every distinct feasible deviation,
even after a commitment beyond the follower's shutdown threshold. -/
theorem follower_strict (a b k x y : ℝ) (hb : 0 < b)
    (hy : 0 ≤ y) (hne : y ≠ followerResponse a b k x) :
    profit a b k 1 (leaderFollower x y) <
      profit a b k 1 (leaderFollower x (followerResponse a b k x)) := by
  by_cases hx : 0 ≤ a - k - b * x
  · have hg := follower_gap_active a b k x y hb hx
    have hp := mul_pos hb (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    linarith
  · have hx' : a - k - b * x ≤ 0 := le_of_lt (lt_of_not_ge hx)
    have hg := follower_gap_inactive a b k x y hb hx'
    have hr := followerResponse_inactive a b k x hb hx'
    have hy' : y ≠ 0 := by rwa [hr] at hne
    have hp := mul_pos hb (sq_pos_of_ne_zero hy')
    have hnon := mul_nonneg (show 0 ≤ k + b * x - a by linarith) hy
    linarith

/-- The follower response is the unique global maximizer. -/
theorem follower_best_iff (a b k x y : ℝ) (hb : 0 < b) (hy : 0 ≤ y) :
    (∀ z : ℝ, 0 ≤ z → profit a b k 1 (leaderFollower x z) ≤
      profit a b k 1 (leaderFollower x y)) ↔ y = followerResponse a b k x := by
  constructor
  · intro h
    by_contra hne
    have hs := follower_strict a b k x y hb hy hne
    exact (not_lt_of_ge (h _ (followerResponse_nonneg a b k x))) hs
  · intro he z hz
    rw [he]
    by_cases hze : z = followerResponse a b k x
    · rw [hze]
    · exact (follower_strict a b k x z hb hz hze).le

/-- Leader value after the actual unique follower response. -/
def commitmentValue (a b k x : ℝ) : ℝ :=
  profit a b k 0 (leaderFollower x (followerResponse a b k x))

theorem commitmentValue_active (a b k x : ℝ) (hb : 0 < b)
    (hx : 0 ≤ a - k - b * x) :
    commitmentValue a b k x = x * (a - k - b * x) / 2 := by
  have h := followerResponse_active a b k x hb hx
  simp only [commitmentValue, profit_leaderFollower_left]
  linear_combination -(x / 2) * h

theorem commitmentValue_inactive (a b k x : ℝ) (hb : 0 < b)
    (hx : a - k - b * x ≤ 0) :
    commitmentValue a b k x = x * (a - k - b * x) := by
  simp only [commitmentValue, followerResponse_inactive a b k x hb hx,
    profit_leaderFollower_left]
  ring

/-- Leader optimum at a nonnegative demand margin, with optional shutdown. -/
def commitmentQuantity (a b k : ℝ) : ℝ := max 0 ((a - k) / (2 * b))

/-- Exact loss on the active part of the reaction function. -/
theorem commitment_gap_active (a b k x : ℝ) (hb : 0 < b) (hk : k ≤ a)
    (hx : 0 ≤ a - k - b * x) :
    commitmentValue a b k (commitmentQuantity a b k) - commitmentValue a b k x =
      (b / 2) * (x - commitmentQuantity a b k) ^ 2 := by
  have hq : 2 * b * commitmentQuantity a b k = a - k := by
    rw [commitmentQuantity, max_eq_right (div_nonneg (sub_nonneg.mpr hk) (by positivity))]
    field_simp [hb.ne']
  have hqa : 0 ≤ a - k - b * commitmentQuantity a b k := by
    linarith
  rw [commitmentValue_active a b k _ hb hqa, commitmentValue_active a b k x hb hx]
  linear_combination ((x - commitmentQuantity a b k) / 2) * hq

/-- Global leader strict optimality. At inactive follower commitments
the leader's value is nonpositive, not the extension of the active
quadratic. When demand does not cover cost, both firms shut down. -/
theorem commitment_strict (a b k x : ℝ) (hb : 0 < b) (hx : 0 ≤ x)
    (hne : x ≠ commitmentQuantity a b k) :
    commitmentValue a b k x < commitmentValue a b k (commitmentQuantity a b k) := by
  by_cases hk : k ≤ a
  · by_cases ha : 0 ≤ a - k - b * x
    · have hg := commitment_gap_active a b k x hb hk ha
      have hp := mul_pos (show 0 < b / 2 by positivity)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      linarith
    · have hq : 2 * b * commitmentQuantity a b k = a - k := by
        rw [commitmentQuantity, max_eq_right (div_nonneg (sub_nonneg.mpr hk) (by positivity))]
        field_simp [hb.ne']
      have hqn : 0 ≤ commitmentQuantity a b k := le_max_left _ _
      have hqa : 0 ≤ a - k - b * commitmentQuantity a b k := by linarith
      rw [commitmentValue_active a b k _ hb hqa,
        commitmentValue_inactive a b k x hb (le_of_lt (lt_of_not_ge ha))]
      have hxp : 0 < x := by
        by_contra hn
        have hx0 : x = 0 := le_antisymm (le_of_not_gt hn) hx
        have hneg := lt_of_not_ge ha
        rw [hx0] at hneg
        linarith
      have hneg := mul_neg_of_pos_of_neg hxp (lt_of_not_ge ha)
      have hnon := div_nonneg (mul_nonneg hqn hqa) (by norm_num : (0 : ℝ) ≤ 2)
      linarith
  · have hk' : a ≤ k := le_of_lt (lt_of_not_ge hk)
    have hq : commitmentQuantity a b k = 0 := by
      unfold commitmentQuantity
      exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hk') (by positivity))
    rw [hq] at hne ⊢
    have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hne)
    have hbpos := mul_pos hb hxp
    have hm : a - k - b * x < 0 := by linarith
    rw [commitmentValue_inactive a b k x hb hm.le,
      commitmentValue_inactive a b k 0 hb (by linarith)]
    have hp := mul_neg_of_pos_of_neg hxp hm
    linarith

/-- A unique global leader optimum against the unique continuation. -/
theorem commitment_best_iff (a b k x : ℝ) (hb : 0 < b) (hx : 0 ≤ x) :
    (∀ z : ℝ, 0 ≤ z → commitmentValue a b k z ≤ commitmentValue a b k x) ↔
      x = commitmentQuantity a b k := by
  constructor
  · intro h
    by_contra hn
    exact (not_lt_of_ge (h _ (le_max_left _ _))) (commitment_strict a b k x hb hx hn)
  · intro he z hz
    rw [he]
    by_cases hz' : z = commitmentQuantity a b k
    · rw [hz']
    · exact (commitment_strict a b k z hb hz hz').le

/-- Active demand gives the familiar continuum outcome, not a grid outcome. -/
theorem commitment_outcome (a b k : ℝ) (hb : 0 < b) (hk : k ≤ a) :
    commitmentQuantity a b k = (a - k) / (2 * b) ∧
    followerResponse a b k (commitmentQuantity a b k) = (a - k) / (4 * b) := by
  have hq : commitmentQuantity a b k = (a - k) / (2 * b) :=
    max_eq_right (div_nonneg (sub_nonneg.mpr hk) (by positivity))
  refine ⟨hq, ?_⟩
  rw [hq]
  have hmul : b * ((a - k) / (2 * b)) = (a - k) / 2 := by
    field_simp [hb.ne']
  unfold followerResponse
  rw [hmul, max_eq_right (div_nonneg (by linarith) (by positivity))]
  field_simp [hb.ne']
  ring

/-- Social surplus under linear inverse demand and constant marginal cost. -/
def linearSurplus (a b k Q : ℝ) : ℝ := (a - k) * Q - b * Q ^ 2 / 2

/-- Consumer-plus-producer surplus rises, because the sequential total
moves toward the efficient quantity. The comparison is to the proved
native symmetric Cournot Nash profile. -/
theorem commitment_welfare_gap (a b k : ℝ) (hb : 0 < b) (hk : k ≤ a) :
    linearSurplus a b k (commitmentQuantity a b k +
      followerResponse a b k (commitmentQuantity a b k)) -
    linearSurplus a b k (2 * symmetricQuantity 2 a b k) =
      7 * (a - k) ^ 2 / (288 * b) := by
  obtain ⟨hL, hF⟩ := commitment_outcome a b k hb hk
  rw [hF, hL]
  unfold linearSurplus symmetricQuantity
  norm_num
  field_simp [hb.ne']
  ring

/-- Exact leader gain and follower loss against the native Cournot profile. -/
theorem commitment_profit_gaps (a b k : ℝ) (hb : 0 < b) (hk : k ≤ a) :
    commitmentValue a b k (commitmentQuantity a b k) -
      profit a b k 0 (fun _ : Fin 2 => symmetricQuantity 2 a b k) =
      (a - k) ^ 2 / (72 * b) ∧
    profit a b k 1 (fun _ : Fin 2 => symmetricQuantity 2 a b k) -
      profit a b k 1 (leaderFollower (commitmentQuantity a b k)
        (followerResponse a b k (commitmentQuantity a b k))) =
      7 * (a - k) ^ 2 / (144 * b) := by
  obtain ⟨hL, hF⟩ := commitment_outcome a b k hb hk
  simp only [commitmentValue, profit_leaderFollower_left, profit_leaderFollower_right,
    symmetric_profit_eq a b k hb]
  rw [hF, hL]
  constructor <;> norm_num <;> field_simp [hb.ne'] <;> ring

/-- With nonnegative common cost, the active equilibrium price is
nonnegative; hence price truncation would not change the realized payoffs
at this outcome. This does not assert uniqueness under truncation. -/
theorem commitment_price_nonneg (a b k : ℝ) (hb : 0 < b)
    (hk : k ≤ a) (hk0 : 0 ≤ k) :
    0 ≤ a - b * (commitmentQuantity a b k +
      followerResponse a b k (commitmentQuantity a b k)) := by
  obtain ⟨hL, hF⟩ := commitment_outcome a b k hb hk
  rw [hF, hL]
  have h : b * ((a - k) / (2 * b) + (a - k) / (4 * b)) = 3 * (a - k) / 4 := by
    field_simp [hb.ne']
    ring
  linarith

end MathEconLib.Competition.Cournot
