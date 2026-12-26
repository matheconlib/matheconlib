/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Emergency inventories and storage capacity

A period's net draw is required consumption minus usable receipts. Deliveries can
serve demand immediately. Surplus may be discarded, shortages may not be carried
forward, and no terminal reserve is required. The horizon is finite and noncyclic.
The two thresholds distinguish the cost of buying reserves from the cost of space.

Related method: University of Colorado, CVEN 5393, Reservoir Analysis, Sequent Peak
Analysis. Here opening stock is a decision and the supply record does not repeat.
-/

@[expose] public section

namespace MathEconLibExamples.EmergencyInventory

noncomputable section

/-- A feasible inventory policy may discard any surplus after serving current demand.
The next recursive call checks the bounds on next period's stock. -/
def Survives (K : ℝ) : List ℝ → ℝ → Prop
  | [], s => 0 ≤ s ∧ s ≤ K
  | d :: ds, s => 0 ≤ s ∧ s ≤ K ∧ ∃ t, t ≤ s - d ∧ Survives K ds t

/-- Minimum opening stock with ample storage. -/
def reserve : List ℝ → ℝ
  | [] => 0
  | d :: ds => max 0 (d + reserve ds)

/-- Largest reserve needed at any starting date. -/
def space : List ℝ → ℝ
  | [] => 0
  | d :: ds => max (reserve (d :: ds)) (space ds)

/-- Opening stock covers exactly the cumulative deficits from the initial date.
Taking zero periods includes the nonnegativity constraint. -/
theorem reserve_le_iff (ds : List ℝ) (s : ℝ) :
    reserve ds ≤ s ↔ ∀ n : ℕ, (ds.take n).sum ≤ s := by
  induction ds generalizing s with
  | nil => simp [reserve]
  | cons d ds ih =>
    rw [reserve, max_le_iff, add_comm d, ← le_sub_iff_add_le, ih]
    constructor
    · rintro ⟨h, ht⟩ (_ | n)
      · simpa using h
      · simp only [List.take_succ_cons, List.sum_cons]
        linarith [ht n]
    · intro h
      refine ⟨by simpa using h 0, fun n ↦ ?_⟩
      have hn := h (n + 1)
      simp only [List.take_succ_cons, List.sum_cons] at hn
      linarith

/-- Every contiguous block of net draws must fit in the store. -/
theorem space_le_iff (ds : List ℝ) (K : ℝ) :
    space ds ≤ K ↔ ∀ a n : ℕ, ((ds.drop a).take n).sum ≤ K := by
  induction ds with
  | nil => simp [space]
  | cons d ds ih =>
    rw [space, max_le_iff, reserve_le_iff, ih]
    constructor
    · rintro ⟨h, ht⟩ (_ | a) n
      · simpa using h n
      · simpa using ht a n
    · exact fun h ↦ ⟨by simpa using h 0, fun a ↦ by simpa using h (a + 1)⟩

/-- Exact survival test. The reverse implication constructs a policy that carries
precisely the remaining reserve into the next period. -/
theorem survives_iff (K : ℝ) (ds : List ℝ) (s : ℝ) :
    Survives K ds s ↔ reserve ds ≤ s ∧ s ≤ K ∧ space ds ≤ K := by
  induction ds generalizing s with
  | nil =>
    simp only [Survives, reserve, space]
    exact ⟨fun h ↦ ⟨h.1, h.2, h.1.trans h.2⟩, fun h ↦ ⟨h.1, h.2.1⟩⟩
  | cons d ds ih =>
    rw [Survives, space, max_le_iff]
    constructor
    · rintro ⟨hs, hk, t, ht, h⟩
      obtain ⟨hr, _, hc⟩ := (ih t).mp h
      have hds : reserve (d :: ds) ≤ s := by
        rw [reserve, max_le_iff]
        exact ⟨hs, by linarith⟩
      exact ⟨hds, hk, hds.trans hk, hc⟩
    · rintro ⟨hr, hk, _, hc⟩
      rw [reserve, max_le_iff] at hr
      have hp : reserve ds ≤ space ds := by
        cases ds with
        | nil => exact le_rfl
        | cons => exact le_max_left _ _
      exact ⟨hr.1, hk, reserve ds, by linarith [hr.2], (ih _).mpr ⟨le_rfl, hp.trans hc, hc⟩⟩

/-- Keep all available stock up to capacity, observing only the current draw. -/
def KeepsRunning (K : ℝ) : List ℝ → ℝ → Prop
  | [], s => 0 ≤ s ∧ s ≤ K
  | d :: ds, s => 0 ≤ s ∧ s ≤ K ∧ KeepsRunning K ds (min K (s - d))

/-- No advance knowledge of future deliveries is needed to implement a feasible plan.
The same retention rule succeeds on every path that admits any policy. -/
theorem keepsRunning_iff (K : ℝ) (ds : List ℝ) (s : ℝ) :
    KeepsRunning K ds s ↔ Survives K ds s := by
  induction ds generalizing s with
  | nil => exact Iff.rfl
  | cons d ds ih =>
    rw [KeepsRunning, ih, Survives]
    constructor
    · exact fun h ↦ ⟨h.1, h.2.1, _, min_le_right _ _, h.2.2⟩
    · rintro ⟨hs, hk, t, ht, h⟩
      obtain ⟨hr, hc, hp⟩ := (survives_iff _ _ _).mp h
      exact ⟨hs, hk, (survives_iff _ _ _).mpr
        ⟨le_min (hr.trans hc) (hr.trans ht), min_le_left _ _, hp⟩⟩

/-- A single policy withstands an arbitrary set of possible interruptions exactly
when every prefix fits opening stock and every block fits capacity on every path.
The scenario set may be infinite and paths can have different lengths. -/
theorem robust_iff (paths : Set (List ℝ)) (K s : ℝ) :
    (∀ ds ∈ paths, KeepsRunning K ds s) ↔
      ∀ ds ∈ paths, (∀ n : ℕ, (ds.take n).sum ≤ s) ∧ s ≤ K ∧
        ∀ a n : ℕ, ((ds.drop a).take n).sum ≤ K := by
  simp only [keepsRunning_iff, survives_iff, reserve_le_iff, space_le_iff]

/-- For dedicated stores and non-substitutable inputs, a purchasing budget suffices
exactly when each store fits its worst block and the minimum opening bundle is affordable. -/
theorem budget_iff {ι : Type*} [Fintype ι] (path : ι → List ℝ) (K price : ι → ℝ)
    (hp : ∀ i, 0 ≤ price i) (B : ℝ) :
    (∃ s : ι → ℝ, (∀ i, Survives (K i) (path i) (s i)) ∧ ∑ i, price i * s i ≤ B) ↔
      (∀ i, space (path i) ≤ K i) ∧ ∑ i, price i * reserve (path i) ≤ B := by
  constructor
  · rintro ⟨s, h, hb⟩
    have hv i := (survives_iff _ _ _).mp (h i)
    exact ⟨fun i ↦ (hv i).2.2, le_trans (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hv i).1 (hp i)) hb⟩
  · rintro ⟨h, hb⟩
    refine ⟨fun i ↦ reserve (path i), fun i ↦ (survives_iff _ _ _).mpr ⟨le_rfl, ?_, h i⟩, hb⟩
    exact (reserve_le_iff _ _).mpr (by simpa using (space_le_iff _ _).mp (h i) 0)

/-- A surplus of eight between two outages leaves total net draw zero. The first
outage requires two units on hand and the second needs six units of storage. -/
theorem split_outage (K s : ℝ) :
    Survives K [2, -8, 3, 3] s ↔ 2 ≤ s ∧ s ≤ K ∧ 6 ≤ K := by
  rw [survives_iff]
  norm_num [space, reserve, max_def]

end

end MathEconLibExamples.EmergencyInventory
