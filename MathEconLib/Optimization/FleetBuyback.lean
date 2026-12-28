/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Choice.Value
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Fleet buybacks with voluntary retirement

A plan keeps k units of capacity from the original fleet and earns operating profit u.
At a surrender price b, subtract the common payment for retiring everything. The remaining
objective is u − b k. The retirement plan r keeps zero capacity and can have a salvage value.
Every other feasible plan keeps strictly positive capacity. No compactness is imposed.

A supremum of incremental profit per retained unit pins down when retirement is optimal.
At the boundary the exact set of ties depends on attainment. Capacity comparative statics
apply even across ties. They concern installed capacity, without a claim about realized catch.
-/

public section

namespace MathEconLib.Optimization.FleetBuyback

open MathEconLib.Choice

variable {X : Type*} {S : Set X} {u k : X → ℝ} {r : X} {b c t : ℝ}

/-- Retirement is optimal exactly when the payment covers every active plan's
incremental profit per unit retained. -/
theorem retirement_iff (hr : r ∈ S) (hz : k r = 0)
    (hk : ∀ x ∈ S, x ≠ r → 0 < k x) (u : X → ℝ) (b : ℝ) :
    r ∈ ChoiceFunction.ofValue (fun x ↦ u x - b * k x) S ↔
      ∀ x ∈ S, x ≠ r → (u x - u r) / k x ≤ b := by
  rw [ChoiceFunction.mem_ofValue]
  constructor
  · intro h x hx hxr
    have hle : u x - b * k x ≤ u r - b * k r := h.2 hx
    rw [hz, mul_zero, sub_zero] at hle
    exact (div_le_iff₀ (hk x hx hxr)).2 (sub_le_comm.mp hle)
  · intro h
    refine ⟨hr, ?_⟩
    intro x hx
    change u x - b * k x ≤ u r - b * k r
    by_cases hxr : x = r
    · rw [hxr]
    rw [hz, mul_zero, sub_zero]
    exact sub_le_comm.mp ((div_le_iff₀ (hk x hx hxr)).1 (h x hx hxr))

/-- The least weakly implementing signed payment is the supremal incremental return,
even if no operating plan realizes that return. -/
theorem retirement_threshold (hr : r ∈ S) (hz : k r = 0)
    (hk : ∀ x ∈ S, x ≠ r → 0 < k x)
    (ht : IsLUB ((fun x ↦ (u x - u r) / k x) '' (S \ {r})) t) (b : ℝ) :
    r ∈ ChoiceFunction.ofValue (fun x ↦ u x - b * k x) S ↔ t ≤ b := by
  rw [retirement_iff hr hz hk]
  constructor
  · intro h
    apply ht.2
    rintro _ ⟨x, ⟨hx, hxr⟩, rfl⟩
    exact h x hx hxr
  · intro h x hx hxr
    exact (ht.1 ⟨x, ⟨hx, hxr⟩, rfl⟩).trans h

/-- Whenever retirement is optimal, an active plan is also chosen precisely at its
break-even price. -/
theorem active_iff_eq {x : X} (hx : x ∈ S) (hpos : 0 < k x) (hz : k r = 0)
    (h : r ∈ ChoiceFunction.ofValue (fun y ↦ u y - b * k y) S) :
    x ∈ ChoiceFunction.ofValue (fun y ↦ u y - b * k y) S ↔ (u x - u r) / k x = b := by
  rw [ChoiceFunction.mem_ofValue] at h ⊢
  have he : u r - b * k r = u r := by rw [hz, mul_zero, sub_zero]
  rw [div_eq_iff hpos.ne']
  constructor
  · intro h'
    have h₁ : u x - b * k x ≤ u r - b * k r := h.2 hx
    have h₂ : u r - b * k r ≤ u x - b * k x := h'.2 h.1
    linarith
  · intro heq
    refine ⟨hx, ?_⟩
    intro y hy
    have hle : u y - b * k y ≤ u r - b * k r := h.2 hy
    change u y - b * k y ≤ u x - b * k x
    linarith

/-- Retirement is the unique choice iff the price reaches the threshold and is
not the incremental return of any active plan. -/
theorem unique_retirement_iff (hr : r ∈ S) (hz : k r = 0)
    (hk : ∀ x ∈ S, x ≠ r → 0 < k x)
    (ht : IsLUB ((fun x ↦ (u x - u r) / k x) '' (S \ {r})) t) (b : ℝ) :
    ChoiceFunction.ofValue (fun x ↦ u x - b * k x) S = {r} ↔
      t ≤ b ∧ b ∉ (fun x ↦ (u x - u r) / k x) '' (S \ {r}) := by
  constructor
  · intro he
    have h : r ∈ ChoiceFunction.ofValue (fun x ↦ u x - b * k x) S := by
      rw [he]
      exact Set.mem_singleton r
    refine ⟨(retirement_threshold hr hz hk ht b).1 h, ?_⟩
    rintro ⟨x, ⟨hx, hxr⟩, heq⟩
    have hm := (active_iff_eq hx (hk x hx hxr) hz h).2 heq
    rw [he] at hm
    exact hxr hm
  · rintro ⟨hl, hn⟩
    have h := (retirement_threshold hr hz hk ht b).2 hl
    ext x
    constructor
    · intro hm
      by_contra hxr
      have hx := (ChoiceFunction.mem_ofValue _).1 hm |>.1
      exact hn ⟨x, ⟨hx, hxr⟩, (active_iff_eq hx (hk x hx hxr) hz h).1 hm⟩
    · intro he
      rw [Set.mem_singleton_iff.mp he]
      exact h

/-- Every optimal response to a strictly higher payment retains weakly less capacity
than every optimal response at the old payment. -/
theorem retained_antitone {x y : X} (hbc : b < c)
    (hx : x ∈ ChoiceFunction.ofValue (fun z ↦ u z - b * k z) S)
    (hy : y ∈ ChoiceFunction.ofValue (fun z ↦ u z - c * k z) S) : k y ≤ k x := by
  rw [ChoiceFunction.mem_ofValue] at hx hy
  have h₁ : u y - b * k y ≤ u x - b * k x := hx.2 hy.1
  have h₂ : u x - c * k x ≤ u y - c * k y := hy.2 hx.1
  by_contra! h
  linarith [mul_pos (sub_pos.mpr hbc) (sub_pos.mpr h)]

end MathEconLib.Optimization.FleetBuyback
