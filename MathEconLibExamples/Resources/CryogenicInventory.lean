/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Emergency reserves with proportional boil-off

Each period begins with inventory exposed to losses. A fraction r survives before
receipts and consumption occur. Net draw is consumption less usable receipts.
Any excess can be discarded before the next storage check. A physical retention
rate lies in (0,1]. The algebra also covers any positive multiplier.
No terminal target, transfer limits or engineering calibration are assumed.
-/

@[expose] public section

namespace MathEconLibExamples.CryogenicInventory

noncomputable section

/-- Feasible operation of a tank of capacity K, with no unmet demand. -/
def Survives (r K : ℝ) : List ℝ → ℝ → Prop
  | [], s => 0 ≤ s ∧ s ≤ K
  | d :: ds, s => 0 ≤ s ∧ s ≤ K ∧ ∃ t, t ≤ r * s - d ∧ Survives r K ds t

/-- Least stock before the first loss, ignoring storage limits. -/
def reserve (r : ℝ) : List ℝ → ℝ
  | [] => 0
  | d :: ds => max 0 ((d + reserve r ds) / r)

/-- Minimum tank size over all remaining starting dates. -/
def tank (r : ℝ) : List ℝ → ℝ
  | [] => 0
  | d :: ds => max (reserve r (d :: ds)) (tank r ds)

/-- Signed sum of draws in opening units. The first draw is divided by r,
the second by r squared, and so on. -/
def openingUnits (r : ℝ) : List ℝ → ℝ
  | [] => 0
  | d :: ds => (d + openingUnits r ds) / r

variable {r : ℝ}

theorem reserve_nonneg (r : ℝ) (ds : List ℝ) : 0 ≤ reserve r ds := by
  cases ds with
  | nil => exact le_rfl
  | cons => exact le_max_left _ _

/-- The largest loss-adjusted prefix deficit is exactly the opening reserve. -/
theorem reserve_le_iff (hr : 0 < r) (ds : List ℝ) (s : ℝ) :
    reserve r ds ≤ s ↔ ∀ n : ℕ, openingUnits r (ds.take n) ≤ s := by
  induction ds generalizing s with
  | nil => simp [reserve, openingUnits]
  | cons d ds ih =>
    rw [reserve, max_le_iff, div_le_iff₀ hr, add_comm d, ← le_sub_iff_add_le, ih]
    constructor
    · rintro ⟨hs, h⟩ (_ | n)
      · exact hs
      · rw [List.take_succ_cons, openingUnits, div_le_iff₀ hr]
        linarith [h n]
    · intro h
      refine ⟨h 0, fun n ↦ ?_⟩
      have he := h (n + 1)
      rw [List.take_succ_cons, openingUnits, div_le_iff₀ hr] at he
      linarith

/-- All contiguous blocks must fit, with losses counted from each block's start. -/
theorem tank_le_iff (hr : 0 < r) (ds : List ℝ) (K : ℝ) :
    tank r ds ≤ K ↔ ∀ a n : ℕ, openingUnits r ((ds.drop a).take n) ≤ K := by
  induction ds with
  | nil => simp [tank, openingUnits]
  | cons d ds ih =>
    rw [tank, max_le_iff, reserve_le_iff hr, ih]
    exact ⟨fun h a ↦ by cases a with
      | zero => exact h.1
      | succ a => exact h.2 a, fun h ↦ ⟨h 0, fun a ↦ h (a + 1)⟩⟩

/-- The opening and tank bounds bind simultaneously whenever the tank is large enough. -/
theorem survives_iff (hr : 0 < r) (K : ℝ) (ds : List ℝ) (s : ℝ) :
    Survives r K ds s ↔ reserve r ds ≤ s ∧ s ≤ K ∧ tank r ds ≤ K := by
  induction ds generalizing s with
  | nil =>
    simp only [Survives, reserve, tank]
    exact ⟨fun h ↦ ⟨h.1, h.2, h.1.trans h.2⟩, fun h ↦ ⟨h.1, h.2.1⟩⟩
  | cons d ds ih =>
    rw [Survives, tank, max_le_iff, reserve, max_le_iff, div_le_iff₀ hr]
    constructor
    · rintro ⟨hs, hk, t, ht, h⟩
      obtain ⟨hn, _, hc⟩ := (ih t).mp h
      have he : d + reserve r ds ≤ s * r := by linarith
      exact ⟨⟨hs, he⟩, hk, max_le (hs.trans hk) (((div_le_iff₀ hr).mpr he).trans hk), hc⟩
    · rintro ⟨⟨hs, he⟩, hk, _, hc⟩
      have hp : reserve r ds ≤ tank r ds := by
        cases ds with
        | nil => exact le_rfl
        | cons => exact le_max_left _ _
      exact ⟨hs, hk, reserve r ds, by linarith, (ih _).mpr ⟨le_rfl, hp.trans hc, hc⟩⟩

/-- Higher retention preserves feasibility, even with intermittent replenishment. -/
theorem survives_mono {q K s : ℝ} (hrq : r ≤ q) (ds : List ℝ)
    (h : Survives r K ds s) : Survives q K ds s := by
  induction ds generalizing s with
  | nil => exact h
  | cons d ds ih =>
    obtain ⟨hs, hk, t, ht, h⟩ := h
    exact ⟨hs, hk, t, ht.trans (sub_le_sub (mul_le_mul_of_nonneg_right hrq hs) le_rfl), ih h⟩

/-- Sharp capital budget for buying both opening inventory and tank capacity.
With nonnegative prices there is no gain from oversizing either component. -/
theorem budget_iff (hr : 0 < r) (ds : List ℝ) (p c B : ℝ) (hp : 0 ≤ p) (hc : 0 ≤ c) :
    (∃ K s, Survives r K ds s ∧ p * s + c * K ≤ B) ↔
      p * reserve r ds + c * tank r ds ≤ B := by
  constructor
  · rintro ⟨K, s, h, hb⟩
    obtain ⟨hs, _, hk⟩ := (survives_iff hr K ds s).mp h
    exact (add_le_add (mul_le_mul_of_nonneg_left hs hp)
      (mul_le_mul_of_nonneg_left hk hc)).trans hb
  · intro h
    refine ⟨tank r ds, reserve r ds, (survives_iff hr _ _ _).mpr ⟨le_rfl, ?_, le_rfl⟩, h⟩
    exact (reserve_le_iff hr _ _).mpr ((tank_le_iff hr ds _).mp le_rfl 0)

/-- Without losses, opening units are the ordinary net draw. -/
theorem lossless (ds : List ℝ) : openingUnits 1 ds = ds.sum := by
  induction ds <;> simp_all [openingUnits]

/-- Two unit draws at 80 percent retention need 45/16 units. -/
theorem two_draws (K s : ℝ) :
    Survives (4 / 5) K [1, 1] s ↔ 45 / 16 ≤ s ∧ s ≤ K := by
  rw [survives_iff (by norm_num : (0 : ℝ) < 4 / 5)]
  norm_num [tank, reserve, max_def]
  exact fun h k ↦ h.trans k

end

end MathEconLibExamples.CryogenicInventory
