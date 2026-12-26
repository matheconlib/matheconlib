/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Certifying a shared investment budget across plants

Each plant reports a plan and an upper bound on its forgone profit at one
common capital charge. The firm can bound the loss from its allocation without
solving the joint problem. Plant values may include discrete investment options.
-/

@[expose] public section

namespace MathEconLibExamples.PlantBudget

variable {I : Type*} [Fintype I]

/-- Plant investment amounts must fit the firm's capital budget. -/
def feasible (B : ℝ) (x : I → ℝ) : Prop := (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ B

/-- Aggregate value before the internal capital charge. -/
noncomputable def total (v : I → ℝ → ℝ) (x : I → ℝ) : ℝ := ∑ i, v i (x i)

variable {B D p : ℝ} {x y : I → ℝ} {v : I → ℝ → ℝ} {e : I → ℝ}

/-- Local errors and the value of unspent funds bound the gain from reallocating.
The comparison budget may differ from the incumbent budget. -/
theorem gain_bound (hp : 0 ≤ p)
    (h : ∀ i, ∀ z : ℝ, 0 ≤ z → v i z - p * z ≤ v i (x i) - p * x i + e i)
    (hy : feasible D y) :
    total v y - total v x ≤ (∑ i, e i) + p * (D - ∑ i, x i) := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ h i (y i) (hy.1 i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  unfold total
  linarith [mul_le_mul_of_nonneg_left hy.2 hp]

/-- A common price and zero priced slack certify an optimal allocation. -/
theorem optimal (hp : 0 ≤ p) (hx : feasible B x)
    (hs : p * (B - ∑ i, x i) = 0)
    (h : ∀ i, ∀ z : ℝ, 0 ≤ z → v i z - p * z ≤ v i (x i) - p * x i) :
    IsGreatest {r | ∃ y, feasible B y ∧ total v y = r} (total v x) := by
  refine ⟨⟨x, hx, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hu := gain_bound (v := v) (x := x) (e := fun _ ↦ 0) hp
    (fun i z hz ↦ by simpa using h i z hz) hy
  simpa [hs, sub_nonpos] using hu

/-- Two affine upper bounds touching at the current allocation support every
capital price between their slopes, even at a kink. -/
theorem supports_between {f : ℝ → ℝ} {a b u : ℝ} (ha : a ≤ p) (hb : p ≤ b)
    (lo : ∀ z : ℝ, 0 ≤ z → f z - f u ≤ a * (z - u))
    (hi : ∀ z : ℝ, 0 ≤ z → f z - f u ≤ b * (z - u))
    (z : ℝ) (hz : 0 ≤ z) : f z - p * z ≤ f u - p * u := by
  rcases le_total u z with h | h
  · linarith [lo z hz, mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr h)]
  · linarith [hi z hz, mul_le_mul_of_nonpos_right hb (sub_nonpos.mpr h)]

/-- Both terms can be necessary simultaneously. A single plant earns a fixed
bonus on any positive investment plus the common price times its spending. -/
theorem sharp (hp : 0 ≤ p) {err : ℝ} (he : 0 ≤ err) :
    ∃ (f : ℝ → ℝ) (x y : Unit → ℝ), feasible 1 x ∧ feasible 1 y ∧
      (∀ z : ℝ, 0 ≤ z → f z - p * z ≤ f (x ()) - p * x () + err) ∧
      f (y ()) - f (x ()) = err + p * (1 - ∑ i, x i) ∧
      (∀ z : ℝ, 0 ≤ z → z ≤ 1 → f z ≤ f (y ())) := by
  refine ⟨fun z ↦ if z = 0 then 0 else p * z + err, fun _ ↦ 0, fun _ ↦ 1,
    by simp [feasible], by simp [feasible], ?_, ?_, ?_⟩
  · intro z _
    by_cases h : z = 0 <;> simp [h, he]
  · simp [add_comm]
  · intro z _ hz
    have hu := mul_le_mul_of_nonneg_left hz hp
    by_cases h : z = 0 <;> simp [h] <;> linarith

end MathEconLibExamples.PlantBudget
