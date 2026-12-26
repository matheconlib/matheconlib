/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Shared warehouse capacity with distinct goods

A known schedule specifies consumption less usable deliveries in common volume units.
Goods cannot substitute for each other. Receipts serve current demand before storage,
surplus can be discarded and initial stocks are chosen freely. Shared space can be
reassigned between dates without cost. The horizon includes the terminal date.
-/

@[expose] public section

namespace MathEconLibExamples.WarehousePooling

noncomputable section

variable {ι : Type*}

/-- The allowed stock vectors are described by a storage constraint at each date. -/
def Feasible (fits : (ι → ℝ) → Prop) : List (ι → ℝ) → (ι → ℝ) → Prop
  | [], x => 0 ≤ x ∧ fits x
  | d :: ds, x => 0 ≤ x ∧ fits x ∧ ∃ y, y ≤ x - d ∧ Feasible fits ds y

/-- Componentwise least opening inventory ignoring capacity. -/
def need : List (ι → ℝ) → ι → ℝ
  | [] => 0
  | d :: ds => fun i ↦ max 0 (d i + need ds i)

/-- Peak use along the minimum inventory path. -/
def peak (use : (ι → ℝ) → ℝ) : List (ι → ℝ) → ℝ
  | [] => use 0
  | d :: ds => max (use (need (d :: ds))) (peak use ds)

/-- Any feasible trajectory dominates the required stocks at every date. -/
theorem necessary {fits : (ι → ℝ) → Prop} {ds : List (ι → ℝ)} {x : ι → ℝ}
    (h : Feasible fits ds x) (hd : ∀ a b, a ≤ b → fits b → fits a) :
    need ds ≤ x ∧ ∀ n : ℕ, fits (need (ds.drop n)) := by
  induction ds generalizing x with
  | nil => exact ⟨h.1, fun n ↦ by simpa [need] using hd 0 x h.1 h.2⟩
  | cons d ds ih =>
    obtain ⟨hx, hf, y, hy, hs⟩ := h
    obtain ⟨hn, ht⟩ := ih hs
    have he : need (d :: ds) ≤ x := by
      intro i
      exact max_le (hx i) (by
        have hu : need ds i ≤ x i - d i := (hn.trans hy) i
        linarith)
    refine ⟨he, ?_⟩
    rintro (_ | n)
    · exact hd _ _ he hf
    · simpa using ht n

/-- Attainment by retaining just the next date's requirements. -/
theorem sufficient {fits : (ι → ℝ) → Prop} (ds : List (ι → ℝ))
    (h : ∀ n : ℕ, fits (need (ds.drop n))) : Feasible fits ds (need ds) := by
  induction ds with
  | nil => exact ⟨le_rfl, h 0⟩
  | cons d ds ih =>
    refine ⟨fun i ↦ le_max_left _ _, h 0, need ds, ?_, ih (fun n ↦ h (n + 1))⟩
    intro i
    change need ds i ≤ max 0 (d i + need ds i) - d i
    linarith [le_max_right (0 : ℝ) (d i + need ds i)]

theorem peak_le_iff (use : (ι → ℝ) → ℝ) (ds : List (ι → ℝ)) (K : ℝ) :
    peak use ds ≤ K ↔ ∀ n : ℕ, use (need (ds.drop n)) ≤ K := by
  induction ds with
  | nil => simp [peak, need]
  | cons d ds ih =>
    rw [peak, max_le_iff, ih]
    exact ⟨fun h n ↦ by cases n with
      | zero => exact h.1
      | succ n => exact h.2 n, fun h ↦ ⟨h 0, fun n ↦ h (n + 1)⟩⟩

theorem peak_attained (use : (ι → ℝ) → ℝ) (ds : List (ι → ℝ)) :
    ∃ n : ℕ, peak use ds = use (need (ds.drop n)) := by
  induction ds with
  | nil => exact ⟨0, rfl⟩
  | cons d ds ih =>
    rw [peak]
    rcases le_total (peak use ds) (use (need (d :: ds))) with h | h
    · exact ⟨0, max_eq_left h⟩
    · obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, (max_eq_right h).trans hn⟩

/-- Minimum capacity dedicated to one good. -/
def dedicated (ds : List (ι → ℝ)) (i : ι) := peak (fun x ↦ x i) ds

theorem dedicated_iff (ds : List (ι → ℝ)) (k : ι → ℝ) :
    (∃ x, Feasible (fun y ↦ y ≤ k) ds x) ↔ dedicated ds ≤ k := by
  constructor
  · rintro ⟨x, h⟩ i
    exact (peak_le_iff _ _ _).mpr fun n ↦ (necessary h (fun _ _ h₁ h₂ ↦ h₁.trans h₂)).2 n i
  · exact fun h ↦ ⟨_, sufficient ds fun n i ↦ (peak_le_iff _ _ _).mp (h i) n⟩

variable [Fintype ι]

/-- Minimum flexible capacity. -/
def pooled (ds : List (ι → ℝ)) := peak (fun x ↦ ∑ i, x i) ds

theorem pooled_iff (ds : List (ι → ℝ)) (K : ℝ) :
    (∃ x, Feasible (fun y ↦ ∑ i, y i ≤ K) ds x) ↔ pooled ds ≤ K := by
  rw [pooled, peak_le_iff]
  exact ⟨fun ⟨_, h⟩ ↦ (necessary h (fun _ _ hab hb ↦
    (Finset.sum_le_sum fun i _ ↦ hab i).trans hb)).2, fun h ↦ ⟨_, sufficient ds h⟩⟩

/-- Slack at the busiest shared date gives the exact space saved. -/
theorem savings (ds : List (ι → ℝ)) :
    ∃ n : ℕ, (∑ i, dedicated ds i) - pooled ds =
      ∑ i, (dedicated ds i - need (ds.drop n) i) ∧
      ∀ i, need (ds.drop n) i ≤ dedicated ds i := by
  obtain ⟨n, hn⟩ := peak_attained (fun x ↦ ∑ i, x i) ds
  exact ⟨n, by rw [pooled, hn, Finset.sum_sub_distrib],
    fun i ↦ (peak_le_iff (fun x ↦ x i) ds _).mp le_rfl n⟩

/-- Pooling cannot require more volume than the sum of dedicated capacities. -/
theorem pooled_le (ds : List (ι → ℝ)) : pooled ds ≤ ∑ i, dedicated ds i := by
  obtain ⟨_, he, hl⟩ := savings ds
  exact sub_nonneg.mp (he.symm ▸ (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hl i)) :
    0 ≤ (∑ i, dedicated ds i) - pooled ds)

/-- At a common nonnegative rental price, some pooled lease including a conversion
fee beats every feasible dedicated lease exactly below this fee threshold. -/
theorem fee_iff (ds : List (ι → ℝ)) (p fee : ℝ) (hp : 0 ≤ p) :
    (∃ K, (∃ x, Feasible (fun y ↦ ∑ i, y i ≤ K) ds x) ∧
      ∀ k : ι → ℝ, (∃ x, Feasible (fun y ↦ y ≤ k) ds x) → p * K + fee < p * ∑ i, k i) ↔
      fee < p * ((∑ i, dedicated ds i) - pooled ds) := by
  simp only [pooled_iff, dedicated_iff]
  constructor
  · rintro ⟨K, hk, h⟩
    linarith [h (dedicated ds) le_rfl, mul_le_mul_of_nonneg_left hk hp]
  · intro h
    refine ⟨pooled ds, le_rfl, fun k hk ↦ ?_⟩
    have he : (∑ i, dedicated ds i) ≤ ∑ i, k i := Finset.sum_le_sum fun i _ ↦ hk i
    linarith [mul_le_mul_of_nonneg_left he hp]

/-- Strict savings occur exactly when no date maximizes every good simultaneously. -/
theorem strict_iff (ds : List (ι → ℝ)) :
    pooled ds < ∑ i, dedicated ds i ↔
      ¬ ∃ n : ℕ, ∀ i, need (ds.drop n) i = dedicated ds i := by
  constructor
  · rintro h ⟨n, hn⟩
    have he := (peak_le_iff (fun x ↦ ∑ i, x i) ds _).mp le_rfl n
    simp only [hn] at he
    exact h.not_ge he
  · intro h
    obtain ⟨n, hn⟩ := peak_attained (fun x ↦ ∑ i, x i) ds
    rw [pooled, hn]
    have hl (i : ι) := (peak_le_iff (fun x ↦ x i) ds _).mp le_rfl n
    exact lt_of_le_of_ne (Finset.sum_le_sum fun i _ ↦ hl i) fun he ↦
      h ⟨n, fun i ↦ (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hl j).mp he i (Finset.mem_univ i)⟩

/-- One good is consumed as the other arrives. Capacity falls from ten to five. -/
theorem staggered :
    let ds : List (Bool → ℝ) := [fun i ↦ if i then 5 else -5, fun i ↦ if i then 0 else 5]
    pooled ds = 5 ∧ (∑ i, dedicated ds i) = 10 := by
  norm_num [pooled, dedicated, peak, need, Fintype.sum_bool, max_def]

end

end MathEconLibExamples.WarehousePooling
