/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.BigOperators

/-!
# Sharing capacity across aquaculture units

For a fixed production plan, each tank reports required minus installed capacity for each
service (e.g. pumping and filtration). Positive entries are deficits, negative entries are
spare capacity. Engineering requirements and simultaneous availability are inputs. One unit
of new capacity costs the same at each tank. Upgrades are divisible and have no upper bound.

A common plant can reassign capacity freely within each service. The largest justifiable
connection fee is the value of matched deficits and surpluses, summed across services.
This comparison assumes lossless sharing and excludes any change in operating costs or risk.
-/

@[expose] public section

namespace MathEconLib.Examples.Choice.Aquaculture

open MathEconLib.Preferences

noncomputable section

variable {R T : Type*} [Fintype R]

/-- Purchases must be nonnegative and cover each signed net requirement. -/
def feasible (d : R → ℝ) : Set (R → ℝ) := {x | ∀ r, 0 ≤ x r ∧ d r ≤ x r}

/-- Buy exactly the missing capacity of each service. -/
def upgrade (d : R → ℝ) (r : R) : ℝ := max (d r) 0

/-- Total expenditure at service-specific prices. -/
def cost (p x : R → ℝ) : ℝ := ∑ r, p r * x r

omit [Fintype R] in
theorem upgrade_le_iff (d x : R → ℝ) : upgrade d ≤ x ↔ x ∈ feasible d := by
  simp only [Pi.le_def, upgrade, max_le_iff, feasible, Set.mem_ofPred_eq, and_comm]

variable {p : R → ℝ} (hp : ∀ r, 0 ≤ p r)

include hp in
theorem cost_upgrade_le {d x : R → ℝ} (hx : x ∈ feasible d) :
    cost p (upgrade d) ≤ cost p x :=
  Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ((upgrade_le_iff d x).mpr hx r) (hp r)

include hp in
/-- Exact budget test, including equality at the minimum. -/
theorem affordable_iff (d : R → ℝ) (b : ℝ) :
    (∃ x ∈ feasible d, cost p x ≤ b) ↔ cost p (upgrade d) ≤ b := by
  constructor
  · rintro ⟨x, hx, h⟩
    exact (cost_upgrade_le hp hx).trans h
  · exact fun h ↦ ⟨_, (upgrade_le_iff d _).mp le_rfl, h⟩

include hp in
/-- All optimal purchases. Only a free service can be bought in excess. -/
theorem mem_maximizers_iff (d x : R → ℝ) :
    x ∈ MathEconLib.Choice.maximizers (Preference.ofUtility fun y ↦ -cost p y) (feasible d) ↔
      x ∈ feasible d ∧ ∀ r, p r = 0 ∨ x r = upgrade d r := by
  change (x ∈ feasible d ∧ ∀ y ∈ feasible d, -cost p y ≤ -cost p x) ↔ _
  refine and_congr_right fun hx ↦ ?_
  have he : cost p (upgrade d) = cost p x ↔ ∀ r, p r = 0 ∨ x r = upgrade d r := by
    unfold cost
    rw [Finset.sum_eq_sum_iff_of_le (fun r _ ↦
      mul_le_mul_of_nonneg_left ((upgrade_le_iff d x).mpr hx r) (hp r))]
    simp only [Finset.mem_univ, forall_const]
    exact forall_congr' fun r ↦ by
      rw [mul_eq_mul_left_iff]
      simp only [or_comm, eq_comm]
  rw [← he]
  constructor
  · exact fun h ↦ le_antisymm (cost_upgrade_le hp hx)
      (neg_le_neg_iff.mp (h _ ((upgrade_le_iff d _).mp le_rfl)))
  · exact fun h y hy ↦ neg_le_neg (h ▸ cost_upgrade_le hp hy)

variable [Fintype T]

/-- Reusable capacity equals the smaller of total deficit and total spare capacity. -/
def matched (a : T → ℝ) : ℝ := min (∑ t, max (a t) 0) (∑ t, max (-a t) 0)

theorem matched_eq (a : T → ℝ) :
    matched a = (∑ t, max (a t) 0) - max (∑ t, a t) 0 := by
  have h : (∑ t, max (a t) 0) - (∑ t, max (-a t) 0) = ∑ t, a t := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rcases le_total (a t) 0 with ht | ht
    · rw [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht), zero_sub, neg_neg]
    · rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), sub_zero]
  unfold matched
  rcases le_total (∑ t, a t) 0 with ha | ha
  · rw [max_eq_right ha, sub_zero, min_eq_left (by linarith)]
  · rw [max_eq_left ha, min_eq_right (by linarith)]
    linarith

/-- Separate minimum bills minus the common plant's minimum bill, at nonnegative prices.
The accounting identity itself holds for arbitrary prices. -/
theorem pooling_savings (p : R → ℝ) (d : T → R → ℝ) :
    (∑ t, cost p (upgrade (d t))) - cost p (upgrade fun r ↦ ∑ t, d t r) =
      ∑ r, p r * matched (fun t ↦ d t r) := by
  unfold cost upgrade
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [matched_eq, mul_sub, Finset.mul_sum]

include hp in
/-- A pooled purchase can match the separate minimum bills after the connection fee
exactly when the fee does not exceed the value of reusable capacity. -/
theorem connection_fee_iff (d : T → R → ℝ) (fee : ℝ) :
    (∃ x ∈ feasible (fun r ↦ ∑ t, d t r),
      cost p x + fee ≤ ∑ t, cost p (upgrade (d t))) ↔
      fee ≤ ∑ r, p r * matched (fun t ↦ d t r) := by
  simp_rw [← le_sub_iff_add_le]
  rw [affordable_iff hp, ← pooling_savings]
  constructor <;> intro h <;> linarith

private theorem deficit_pos_iff (a : T → ℝ) :
    0 < ∑ t, max (a t) 0 ↔ ∃ t, 0 < a t := by
  constructor
  · intro h
    by_contra! hn
    simp [fun t ↦ max_eq_right (hn t)] at h
  · rintro ⟨t, ht⟩
    exact Finset.sum_pos' (fun i _ ↦ le_max_right _ _)
      ⟨t, Finset.mem_univ _, ht.trans_le (le_max_left _ _)⟩

include hp in
/-- Strict savings require a deficit and spare capacity in the same priced service. -/
theorem pooling_strict_iff (d : T → R → ℝ) :
    cost p (upgrade fun r ↦ ∑ t, d t r) < ∑ t, cost p (upgrade (d t)) ↔
      ∃ r, 0 < p r ∧ (∃ t, 0 < d t r) ∧ ∃ u, d u r < 0 := by
  rw [← sub_pos, pooling_savings]
  have h (r : R) : 0 ≤ matched (fun t ↦ d t r) :=
    le_min (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
      (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
  have he (r : R) : 0 < matched (fun t ↦ d t r) ↔
      (∃ t, 0 < d t r) ∧ ∃ u, d u r < 0 := by
    simp only [matched, lt_min_iff, deficit_pos_iff, neg_pos]
  constructor
  · intro hs
    have hz : (∑ _r : R, (0 : ℝ)) < ∑ r, p r * matched (fun t ↦ d t r) := by simpa using hs
    obtain ⟨r, _, hr⟩ := Finset.exists_lt_of_sum_lt hz
    exact ⟨r, pos_of_mul_pos_left hr (h r), (he r).mp (pos_of_mul_pos_right hr (hp r))⟩
  · rintro ⟨r, hr, hd⟩
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hp i) (h i))
      ⟨r, Finset.mem_univ _, mul_pos hr ((he r).mpr hd)⟩

/-- Pumping deficits of 5 and spare capacity of 3 save 6 at price 2.
Both tanks have spare filtration capacity, worth nothing at the margin. -/
example (fee : ℝ) :
    let d : Bool → Bool → ℝ := fun t pump ↦ if pump then (if t then 5 else -3) else -4
    let p : Bool → ℝ := fun pump ↦ if pump then 2 else 10
    (∃ x ∈ feasible (fun r ↦ ∑ t, d t r), cost p x + fee ≤ ∑ t, cost p (upgrade (d t))) ↔
      fee ≤ 6 := by
  intro d p
  rw [connection_fee_iff (p := p) (by intro r; cases r <;> norm_num [p])]
  norm_num [Fintype.sum_bool, matched, p, d, max_def, min_def]

end

end MathEconLib.Examples.Choice.Aquaculture
