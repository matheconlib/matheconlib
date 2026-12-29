/-
Copyright (c) 2026 Sven Hardy Benson, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson, Bo Cowgill
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.Rat

/-!
# Investing in a serial production line

Every stage must pass the same rate of finished output. Expansion is divisible and each
stage has a constant nonnegative price per unit of added capacity. A proposed rate can be
checked by buying just the shortfalls. To certify that no higher rate is affordable,
exhibit a group with positive total price whose combined budget bound is tight.
If all stages expand for free, every nonnegative rate is affordable.

This finite special case of weak duality (Boyd and Vandenberghe (2004), *Convex Optimization*,
§5.2.2, [DOI: 10.1017/CBO9780511804441](https://doi.org/10.1017/CBO9780511804441)) needs no
solver or choice of a unique bottleneck. The ordered field can be ℚ for exact project data.
See [#1426](https://github.com/matheconlib/matheconlib/issues/1426) and the free-stage case
in [#1206](https://github.com/matheconlib/matheconlib/pull/1206).
-/

@[expose] public section

namespace MathEconLib.Examples.Choice.SerialExpansion

open Finset MathEconLib MathEconLib.Preferences

variable {ι K : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (c p : ι → K) (B q : K)

/-- Rates attainable by some nonnegative expansion plan within budget. -/
def attainable : Set K :=
  {r | 0 ≤ r ∧ ∃ x : ι → K, (∀ i, 0 ≤ x i) ∧ (∀ i, r ≤ c i + x i) ∧
    ∑ i, p i * x i ≤ B}

/-- Cost of buying exactly the missing capacity at each stage. -/
def spend : K := ∑ i, p i * max 0 (q - c i)

/-- Even free expansion at some stages preserves the minimum budget formula. -/
theorem mem_attainable_iff (hp : ∀ i, 0 ≤ p i) :
    q ∈ attainable c p B ↔ 0 ≤ q ∧ spend c p q ≤ B := by
  constructor
  · rintro ⟨hq, x, hx, hr, hb⟩
    refine ⟨hq, le_trans (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (max_le (hx i) ?_) (hp i)) hb⟩
    exact sub_le_iff_le_add'.mpr (hr i)
  · rintro ⟨hq, hb⟩
    exact ⟨hq, fun i ↦ max 0 (q - c i), fun _ ↦ le_max_left _ _,
      fun _ ↦ sub_le_iff_le_add'.mp (le_max_right _ _), hb⟩

/-- Upper bound obtained by allowing one group to use the entire budget. Only
nonempty groups with positive total price give certificates. -/
def bound (s : Finset ι) : K := (B + ∑ i ∈ s, p i * c i) / ∑ i ∈ s, p i

omit [Fintype ι] in
private theorem le_bound_iff {s : Finset ι} (hs : 0 < ∑ i ∈ s, p i) :
    q ≤ bound c p B s ↔ ∑ i ∈ s, p i * (q - c i) ≤ B := by
  unfold bound
  simp_rw [mul_sub]
  rw [sum_sub_distrib, sub_le_iff_le_add, le_div_iff₀ hs, mul_comm q, sum_mul]

omit [Fintype ι] [IsStrictOrderedRing K] in
private theorem nonempty_of_pos_sum {s : Finset ι} (hs : 0 < ∑ i ∈ s, p i) : s.Nonempty :=
  s.eq_empty_or_nonempty.resolve_left fun h ↦ by simp [h] at hs

/-- The bounds from groups of positive total price characterize affordability
even when some stages are free. -/
theorem mem_attainable_iff_positive_bounds (hp : ∀ i, 0 ≤ p i) (hB : 0 ≤ B) :
    q ∈ attainable c p B ↔
      0 ≤ q ∧ ∀ s : Finset ι, 0 < ∑ i ∈ s, p i → q ≤ bound c p B s := by
  rw [mem_attainable_iff c p B q hp]
  refine and_congr_right fun _ ↦ ⟨fun hb s hs ↦ ?_, fun h ↦ ?_⟩
  · apply (le_bound_iff c p B q hs).mpr
    exact le_trans (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (le_max_right 0 (q - c i)) (hp i))
      ((sum_le_univ_sum_of_nonneg fun i ↦ mul_nonneg (hp i) (le_max_left _ _)).trans hb)
  · let s := univ.filter fun i ↦ c i < q
    have he : spend c p q = ∑ i ∈ s, p i * (q - c i) := by
      unfold spend
      rw [← sum_filter_of_ne (p := fun i ↦ c i < q) (by
        intro i _ hi
        exact lt_of_not_ge fun hge ↦ hi (by
          rw [max_eq_left (sub_nonpos.mpr hge), mul_zero]))]
      exact sum_congr rfl fun i hi ↦ by
        rw [max_eq_right (sub_nonneg.mpr (mem_filter.mp hi).2.le)]
    rw [he]
    rcases (sum_nonneg fun i _ ↦ hp i : 0 ≤ ∑ i ∈ s, p i).eq_or_lt with hzero | hs
    · have hfree := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ hp i)).mp hzero.symm
      rw [sum_eq_zero fun i hi ↦ by rw [hfree i hi, zero_mul]]
      exact hB
    · exact (le_bound_iff c p B q hs).mp (h s hs)

/-- All group bounds together are sufficient. For the converse direction it suffices
to test the stages strictly short of the target, possibly none at zero spend. -/
theorem mem_attainable_iff_bounds (hp : ∀ i, 0 < p i) (hB : 0 ≤ B) :
    q ∈ attainable c p B ↔ 0 ≤ q ∧ ∀ s : Finset ι, s.Nonempty → q ≤ bound c p B s := by
  rw [mem_attainable_iff_positive_bounds c p B q (fun i ↦ (hp i).le) hB]
  refine and_congr_right fun _ ↦ ⟨fun h s hs ↦ h s (sum_pos (fun i _ ↦ hp i) hs), ?_⟩
  exact fun h s hs ↦ h s (nonempty_of_pos_sum p hs)

/-- If some capacity has a positive expansion price, the least positive-price
group bound is itself attainable. -/
theorem exists_attainable_bound_of_sum_pos (hc : ∀ i, 0 ≤ c i)
    (hp : ∀ i, 0 ≤ p i) (hB : 0 ≤ B) (hprice : 0 < ∑ i, p i) :
    ∃ s : Finset ι, (0 < ∑ i ∈ s, p i) ∧ bound c p B s ∈ attainable c p B := by
  classical
  let groups := (univ : Finset ι).powerset.filter fun s ↦ 0 < ∑ i ∈ s, p i
  have hm (s : Finset ι) : s ∈ groups ↔ 0 < ∑ i ∈ s, p i := by simp [groups]
  obtain ⟨s, hs, hmin⟩ := exists_min_image groups (bound c p B) ⟨univ, (hm _).mpr hprice⟩
  have hspos := (hm s).mp hs
  refine ⟨s, hspos, (mem_attainable_iff_positive_bounds c p B _ hp hB).mpr ⟨?_, ?_⟩⟩
  · exact div_nonneg (add_nonneg hB (sum_nonneg fun i _ ↦ mul_nonneg (hp i) (hc i))) hspos.le
  · exact fun t ht ↦ hmin t ((hm t).mpr ht)

/-- At least one group's bound is itself attainable, even with tied capacities. -/
theorem exists_attainable_bound [Nonempty ι] (hc : ∀ i, 0 ≤ c i)
    (hp : ∀ i, 0 < p i) (hB : 0 ≤ B) :
    ∃ s : Finset ι, s.Nonempty ∧ bound c p B s ∈ attainable c p B := by
  obtain ⟨s, hs, hq⟩ := exists_attainable_bound_of_sum_pos c p B hc (fun i ↦ (hp i).le) hB
    (sum_pos (fun i _ ↦ hp i) univ_nonempty)
  exact ⟨s, nonempty_of_pos_sum p hs, hq⟩

/-- With positive total price, a feasible rate is greatest exactly when a group
of positive total price certifies it. -/
theorem mem_maximizers_iff_positive_bounds (hc : ∀ i, 0 ≤ c i)
    (hp : ∀ i, 0 ≤ p i) (hB : 0 ≤ B) (hprice : 0 < ∑ i, p i) :
    q ∈ Choice.maximizers (Preference.ofUtility id) (attainable c p B) ↔
      q ∈ attainable c p B ∧ ∃ s : Finset ι, (0 < ∑ i ∈ s, p i) ∧ q = bound c p B s := by
  rw [Choice.mem_maximizers_ofUtility]
  have upper := fun r (hr : r ∈ attainable c p B) ↦
    ((mem_attainable_iff_positive_bounds c p B r hp hB).mp hr).2
  constructor
  · rintro ⟨hq, hmax⟩
    obtain ⟨s, hs, hr⟩ := exists_attainable_bound_of_sum_pos c p B hc hp hB hprice
    exact ⟨hq, s, hs, le_antisymm (upper q hq s hs) (hmax hr)⟩
  · rintro ⟨hq, s, hs, rfl⟩
    exact ⟨hq, fun r hr ↦ upper r hr s hs⟩

/-- A feasible rate maximizes output exactly when one group certifies it. -/
theorem mem_maximizers_iff [Nonempty ι] (hc : ∀ i, 0 ≤ c i)
    (hp : ∀ i, 0 < p i) (hB : 0 ≤ B) :
    q ∈ Choice.maximizers (Preference.ofUtility id) (attainable c p B) ↔
      q ∈ attainable c p B ∧ ∃ s : Finset ι, s.Nonempty ∧ q = bound c p B s := by
  rw [mem_maximizers_iff_positive_bounds c p B q hc (fun i ↦ (hp i).le) hB
    (sum_pos (fun i _ ↦ hp i) univ_nonempty)]
  constructor
  · rintro ⟨hq, s, hs, he⟩
    exact ⟨hq, s, nonempty_of_pos_sum p hs, he⟩
  · rintro ⟨hq, s, hs, he⟩
    exact ⟨hq, s, sum_pos (fun i _ ↦ hp i) hs, he⟩

/-- If all capacity expansion is free, every nonnegative rate is affordable. -/
theorem attainable_eq_Ici_of_eq_zero (hp : ∀ i, p i = 0) (hB : 0 ≤ B) :
    attainable c p B = Set.Ici 0 := by
  ext r
  rw [mem_attainable_iff c p B r (fun i ↦ (hp i).ge)]
  simp [spend, hp, hB]

/-- A group of positive total price with a tight budget bound gives an upper
bound on the change in output at a different budget. -/
theorem rate_change_le_of_sum_pos (hp : ∀ i, 0 ≤ p i) {s : Finset ι} (hs : 0 < ∑ i ∈ s, p i)
    (ht : q = bound c p B s) {B' r : K} (hB' : 0 ≤ B') (hr : r ∈ attainable c p B') :
    r - q ≤ (B' - B) / ∑ i ∈ s, p i := by
  have h := ((mem_attainable_iff_positive_bounds c p B' r hp hB').mp hr).2 s hs
  refine (sub_le_sub h (le_refl q)).trans ?_
  rw [ht, bound, bound, ← sub_div, add_sub_add_right_eq_sub]

/-- A tight group at the original budget bounds the gain from any budget change.
Applying this again with the two budgets reversed gives the other side. -/
theorem rate_change_le (hp : ∀ i, 0 < p i) {s : Finset ι} (hs : s.Nonempty)
    (ht : q = bound c p B s) {B' r : K} (hB' : 0 ≤ B') (hr : r ∈ attainable c p B') :
    r - q ≤ (B' - B) / ∑ i ∈ s, p i := by
  exact rate_change_le_of_sum_pos c p B q (fun i ↦ (hp i).le)
    (sum_pos (fun i _ ↦ hp i) hs) ht hB' hr

/-- With two stages initially at ten and unit prices, six buys a rate of thirteen.
Either stage alone would give the loose bound sixteen. -/
example : (13 : ℚ) ∈ Choice.maximizers (Preference.ofUtility id)
    (attainable (fun _ : Bool ↦ 10) (fun _ ↦ 1) 6) := by
  rw [mem_maximizers_iff _ _ _ _ (by intro i; norm_num) (by intro i; norm_num) (by norm_num)]
  refine ⟨?_, univ, univ_nonempty, ?_⟩
  · rw [mem_attainable_iff _ _ _ _ (by intro i; norm_num)]
    norm_num [spend, Fintype.sum_bool]
  · norm_num [bound, Fintype.sum_bool]

/- The tight group prices a budget increase: two more units of money buy at most one more
unit of throughput. -/
example (r : ℚ) (hr : r ∈ attainable (fun _ : Bool ↦ 10) (fun _ ↦ 1) 8) : r - 13 ≤ 1 := by
  have h := rate_change_le (fun _ : Bool ↦ (10 : ℚ)) (fun _ ↦ 1) 6 13 (by intro i; norm_num)
    univ_nonempty (by norm_num [bound, Fintype.sum_bool]) (by norm_num) hr
  norm_num [Fintype.sum_bool] at h ⊢
  exact h

example : attainable (fun _ : Bool ↦ (10 : ℚ)) (fun _ ↦ 0) 0 = Set.Ici 0 :=
  attainable_eq_Ici_of_eq_zero _ _ _ (fun _ ↦ rfl) le_rfl

end MathEconLib.Examples.Choice.SerialExpansion
