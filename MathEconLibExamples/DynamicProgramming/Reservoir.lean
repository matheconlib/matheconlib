/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# How much backup pumping can a larger reservoir avoid?

Each period's signed deficit is demand minus available inflow. A negative entry refills
the reservoir. The district may spill water and can pump unlimited backup water at constant
unit cost. A plan may even pump ahead of need. There is no discounting, evaporation, pumping
externality or terminal salvage value. The horizon is any finite list, in chronological order.

Draw from storage first and pump only to cover an immediate shortfall. `greedy_isLeast`
proves this rule minimizes total pumping. The proof selects disjoint runs of periods. Each
run needs at least its net deficit less the water on hand at its start. The first period
has known initial stock and later runs can start with at most capacity. `exists_tight`
finds runs whose bound is exact. Each later run can use at most one reservoir of water.
The initial run can do so only if the project includes the initial fill.

Capacity is priced in units of backup pumping. `zero_optimal_all_iff` shows that zero
capacity is optimal for every sequence of length `t` exactly when the unit price is at least
`⌈t / 2⌉` for a project delivered full or `⌊t / 2⌋` for one delivered empty. `optimal_of_tight`
can certify an optimal capacity for a specific sequence.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.DynamicProgramming.Reservoir

open MathEconLib.Choice MathEconLib.Preferences Set

/-- Attainable pumping totals given capacity `k`, starting stock `s` and deficits.
The inequality permits spilling the residual after meeting demand and storing `z`. -/
def totals (k s : ℝ) : List ℝ → Set ℝ
  | [] => {0}
  | d :: ds => {q | ∃ u z : ℝ, 0 ≤ u ∧ z ∈ Icc 0 k ∧ z ≤ s + u - d ∧
      q - u ∈ totals k z ds}

/-- Total pumping when the district exhausts stored water before using the well. -/
def greedy (k s : ℝ) : List ℝ → ℝ
  | [] => 0
  | d :: ds => max 0 (d - s) + greedy k (min k (max 0 (s - d))) ds

/-- A selection of periods with total deficit `v`, `n` runs starting after the first
period and indicator `b` for selecting the first period. Prepending an unselected
period makes the tail's initial run a later run. Prepending a selected period
either starts a new initial run or extends the tail's initial run. -/
inductive Runs : List ℝ → ℝ → ℕ → ℕ → Prop where
  | nil : Runs [] 0 0 0
  | skip {ds v n b} (d : ℝ) : Runs ds v n b → Runs (d :: ds) v (n + b) 0
  | take {ds v n b} (d : ℝ) : Runs ds v n b → Runs (d :: ds) (d + v) n 1

variable {ds : List ℝ} {v k s q : ℝ} {n b : ℕ}

private theorem Runs.bit (h : Runs ds v n b) : b = 0 ∨ b = 1 := by
  cases h <;> simp

/-- Every run selection gives a lower bound against every competing release plan. -/
theorem Runs.lower_bound (h : Runs ds v n b) (hq : q ∈ totals k s ds) :
    v - n * k - b * s ≤ q := by
  induction h generalizing s q with
  | nil =>
    simp [totals] at hq
    simp [hq]
  | @skip ds v n b d h ih =>
    rw [totals] at hq
    obtain ⟨u, z, hu, hz, _, htail⟩ := hq
    rw [Nat.cast_add, Nat.cast_zero]
    linarith [ih htail, mul_le_mul_of_nonneg_left hz.2 (Nat.cast_nonneg (α := ℝ) b)]
  | @take ds v n b d h ih =>
    rw [totals] at hq
    obtain ⟨u, z, _, hz, hbal, htail⟩ := hq
    have ht := ih htail
    rw [Nat.cast_one]
    rcases h.bit with rfl | rfl
    · rw [Nat.cast_zero] at ht
      linarith [hz.1]
    · rw [Nat.cast_one] at ht
      linarith

/-- The prescribed pumping totals have an actual feasible schedule. -/
theorem greedy_mem (hk : 0 ≤ k) (s : ℝ) (ds : List ℝ) : greedy k s ds ∈ totals k s ds := by
  induction ds generalizing s with
  | nil => simp [greedy, totals]
  | cons d ds ih =>
    rw [greedy, totals]
    refine ⟨max 0 (d - s), min k (max 0 (s - d)), le_max_left _ _,
      ⟨le_min hk (le_max_left _ _), min_le_left _ _⟩, (min_le_right _ _).trans ?_, ?_⟩
    · exact max_le (by linarith [le_max_right (0 : ℝ) (d - s)])
        (by linarith [le_max_left (0 : ℝ) (d - s)])
    · rw [add_sub_cancel_left]
      exact ih _

/-- A run selection attains the pumping total. Extend a selected run backward through
partial stocks, cut it at a full refill, and always include a period with a shortfall. -/
theorem exists_tight (hk : 0 ≤ k) (s : ℝ) (ds : List ℝ) :
    ∃ v n b, Runs ds v n b ∧ greedy k s ds = v - n * k - b * s := by
  induction ds generalizing s with
  | nil => exact ⟨0, 0, 0, .nil, by simp [greedy]⟩
  | cons d ds ih =>
    obtain ⟨v, n, b, h, he⟩ := ih (min k (max 0 (s - d)))
    rw [greedy, he]
    rcases le_total s d with hd | hd
    · refine ⟨_, _, _, h.take d, ?_⟩
      rw [max_eq_right (sub_nonneg.mpr hd), max_eq_left (sub_nonpos.mpr hd),
        min_eq_right hk, Nat.cast_one]
      ring
    rw [max_eq_left (sub_nonpos.mpr hd), max_eq_right (sub_nonneg.mpr hd)]
    rcases le_total k (s - d) with hz | hz
    · refine ⟨_, _, _, h.skip d, ?_⟩
      rw [min_eq_left hz, Nat.cast_add, Nat.cast_zero]
      ring
    rw [min_eq_right hz]
    rcases h.bit with rfl | rfl
    · refine ⟨_, _, _, h.skip d, ?_⟩
      rw [Nat.cast_add, Nat.cast_zero]
      ring
    · refine ⟨_, _, _, h.take d, ?_⟩
      rw [Nat.cast_one]
      ring

/-- Optimality holds against all feasible plans, including pumping in anticipation
of later deficits. The physical application takes initial stock in the capacity interval. -/
theorem greedy_isLeast (hs : s ∈ Icc 0 k) (ds : List ℝ) :
    IsLeast (totals k s ds) (greedy k s ds) := by
  have hk := hs.1.trans hs.2
  obtain ⟨v, n, b, h, he⟩ := exists_tight hk s ds
  exact ⟨greedy_mem hk s ds, fun _ hq ↦ he ▸ h.lower_bound hq⟩

/-- Pumping under a project delivered full or empty. -/
def pumping (full : Bool) (k : ℝ) (ds : List ℝ) : ℝ := greedy k (if full then k else 0) ds

/-- Maximum number of times each unit of capacity can displace pumping. -/
def cycles (full : Bool) (t : ℕ) : ℕ := (t + full.toNat) / 2

/-- A tight bound with `m` runs that can draw on the additional capacity. -/
def Tight (full : Bool) (ds : List ℝ) (k : ℝ) (m : ℕ) : Prop :=
  ∃ v n b, Runs ds v n b ∧ m = (if full then n + b else n) ∧ pumping full k ds = v - m * k

variable {full : Bool}

/-- At every capacity at least one selection gives the exact pumping requirement. -/
theorem exists_tight_count (full : Bool) (hk : 0 ≤ k) (ds : List ℝ) :
    ∃ m, Tight full ds k m := by
  obtain ⟨v, n, b, h, he⟩ := exists_tight hk (if full then k else 0) ds
  refine ⟨_, v, n, b, h, rfl, ?_⟩
  rw [pumping, he]
  cases full <;> simp
  ring

/-- Two distinct runs must be separated by at least one unselected period. -/
theorem Runs.count_le (h : Runs ds v n b) : 2 * (n + b) ≤ ds.length + b := by
  induction h with
  | nil => simp
  | skip d h ih =>
    rw [List.length_cons]
    have := h.bit
    omega
  | take d h ih =>
    rw [List.length_cons]
    omega

variable {m : ℕ} {r p : ℝ}

/-- A tight selection bounds savings from changing capacity, including reductions. -/
theorem Tight.savings_le (h : Tight full ds k m) (hr : 0 ≤ r) :
    pumping full k ds - pumping full r ds ≤ m * (r - k) := by
  obtain ⟨v, n, b, h, rfl, he⟩ := h
  have hl := h.lower_bound (greedy_mem hr (if full then r else 0) ds)
  rw [he, pumping]
  cases full <;> simp at hl ⊢ <;> linarith

/-- One additional unit can displace at most one unit of pumping per alternating
deficit and refill pair, plus one for an unpaired deficit if delivered full. -/
theorem savings_bounds (full : Bool) (ds : List ℝ) (hk : 0 ≤ k) (hkr : k ≤ r) :
    0 ≤ pumping full k ds - pumping full r ds ∧
    pumping full k ds - pumping full r ds ≤ (cycles full ds.length) * (r - k) := by
  have hr := hk.trans hkr
  obtain ⟨m, hm⟩ := exists_tight_count full hk ds
  obtain ⟨l, hl⟩ := exists_tight_count full hr ds
  constructor
  · have h := (hl.savings_le hk).trans
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr hkr))
    linarith
  · refine (hm.savings_le hr).trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hkr))
    obtain ⟨v, n, b, h, rfl, _⟩ := hm
    have := h.count_le
    have := h.bit
    apply Nat.cast_le.mpr
    cases full <;> simp [cycles] <;> omega

/-- Project cost in pumping units for a reservoir of capacity `k` at unit price `p`. -/
def projectCost (full : Bool) (ds : List ℝ) (p k : ℝ) : ℝ := p * k + pumping full k ds

/-- At a candidate capacity, two tight run counts bracketing the unit price certify
global optimality against all nonnegative capacities. The counts may coincide. -/
theorem optimal_of_tight {l : ℕ} (hk : 0 ≤ k)
    (hl : Tight full ds k l) (hm : Tight full ds k m) (hlo : (l : ℝ) ≤ p) (hhi : p ≤ m) :
    k ∈ maximizers (Preference.ofUtility fun z ↦ -projectCost full ds p z) (Ici 0) := by
  rw [mem_maximizers_ofUtility]
  refine ⟨hk, fun z hz ↦ neg_le_neg ?_⟩
  unfold projectCost
  rcases le_total k z with h | h
  · linarith [hl.savings_le (mem_Ici.mp hz), mul_le_mul_of_nonneg_right hlo (sub_nonneg.mpr h)]
  · linarith [hm.savings_le (mem_Ici.mp hz), mul_le_mul_of_nonpos_right hhi (sub_nonpos.mpr h)]

/-- Alternating unit deficits and refills attain the bound at every horizon length. -/
theorem exists_max_savings_full (t : ℕ) :
    ∃ ds : List ℝ, ds.length = t ∧
      greedy 0 0 ds - greedy 1 1 ds = (((t + 1) / 2 : ℕ) : ℝ) := by
  induction t using Nat.twoStepInduction with
  | zero => exact ⟨[], rfl, by norm_num [greedy]⟩
  | one => exact ⟨[1], rfl, by norm_num [greedy]⟩
  | more t ih _ =>
    obtain ⟨ds, hd, he⟩ := ih
    refine ⟨1 :: -1 :: ds, by simp [hd], ?_⟩
    have h : (t + 2 + 1) / 2 = (t + 1) / 2 + 1 := by omega
    rw [h, Nat.cast_add]
    norm_num [greedy]
    linarith

/-- Sharpness for either initial stock. Prepend one refill for an empty reservoir. -/
theorem exists_max_savings (full : Bool) (t : ℕ) :
    ∃ ds : List ℝ, ds.length = t ∧
      pumping full 0 ds - pumping full 1 ds = (cycles full t : ℝ) := by
  cases full with
  | true => exact exists_max_savings_full t
  | false =>
    cases t with
    | zero => exact ⟨[], rfl, by norm_num [pumping, greedy, cycles]⟩
    | succ t =>
      obtain ⟨ds, hd, he⟩ := exists_max_savings_full t
      exact ⟨-1 :: ds, by simp [hd], by simpa [pumping, greedy, cycles] using he⟩

/-- The exact price at which zero capacity is optimal for every inflow and demand
sequence of length `t`. Below this price the alternating path justifies investment. -/
theorem zero_optimal_all_iff (full : Bool) (t : ℕ) (p : ℝ) :
    (∀ ds : List ℝ, ds.length = t →
      0 ∈ maximizers (Preference.ofUtility fun z ↦ -projectCost full ds p z) (Ici 0)) ↔
      (cycles full t : ℝ) ≤ p := by
  constructor
  · intro h
    obtain ⟨ds, hd, he⟩ := exists_max_savings full t
    have h1 : -projectCost full ds p 1 ≤ -projectCost full ds p 0 :=
      ((mem_maximizers_ofUtility _).mp (h ds hd)).2 (show (1 : ℝ) ∈ Ici 0 by norm_num)
    unfold projectCost at h1
    linarith
  · intro hp ds hd
    rw [mem_maximizers_ofUtility]
    refine ⟨le_rfl, fun z hz ↦ neg_le_neg ?_⟩
    have h := (savings_bounds full ds le_rfl (mem_Ici.mp hz)).2
    rw [hd, sub_zero] at h
    unfold projectCost
    linarith [mul_le_mul_of_nonneg_right hp (mem_Ici.mp hz)]

/-- Two four-unit deficits separated by enough inflow to fill a four-unit reservoir. -/
def seasons : List ℝ := [4, -4, 4]

/-- The capacity bound is sharp. Four units of storage displace eight units of pumping. -/
theorem refill_savings :
    greedy 0 0 seasons - greedy 4 4 seasons = 8 := by
  norm_num [greedy, seasons]

/-- A four-unit dam is optimal through price two if delivered full and only through
price one if delivered empty. Both thresholds include the tie with zero capacity. -/
theorem four_optimal_iff (full : Bool) (hp : 0 ≤ p) :
    4 ∈ maximizers (Preference.ofUtility fun z ↦ -projectCost full seasons p z) (Ici 0) ↔
      p ≤ if full then 2 else 1 := by
  constructor
  · intro h
    have he : -projectCost full seasons p 0 ≤ -projectCost full seasons p 4 :=
      ((mem_maximizers_ofUtility _).mp h).2 (show (0 : ℝ) ∈ Ici 0 from le_rfl)
    cases full <;> norm_num [projectCost, pumping, greedy, seasons] at he ⊢ <;> linarith
  · intro h
    have h₀ : Tight full seasons 4 0 := by
      cases full
      · -- The first deficit must be pumped even if capacity is increased.
        exact ⟨_, _, _, ((Runs.nil.skip 4).skip (-4)).take 4, rfl,
          by norm_num [pumping, greedy, seasons]⟩
      · exact ⟨_, _, _, ((Runs.nil.skip 4).skip (-4)).skip 4, rfl,
          by norm_num [pumping, greedy, seasons]⟩
    have hmax : Tight full seasons 4 (if full then 2 else 1) := by
      refine ⟨_, _, _, ((Runs.nil.take 4).skip (-4)).take 4, ?_, ?_⟩ <;>
        cases full <;> norm_num [pumping, greedy, seasons]
    exact optimal_of_tight (by norm_num) h₀ hmax (by simpa using hp)
      (by cases full <;> norm_num at h ⊢ <;> exact h)

end MathEconLib.Examples.DynamicProgramming.Reservoir
