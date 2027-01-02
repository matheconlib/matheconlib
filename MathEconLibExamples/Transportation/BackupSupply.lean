/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# What should a buyer pay for standby supply?

A common finite state determines demand, output from existing contracts and usable backup
quantities. A risk-neutral buyer pays a linear penalty for unmet demand. Deliveries add,
unused output can be discarded for free, and reservation fees add across suppliers.
The bundle test concerns additions to the current portfolio, leaving existing contracts fixed.

For a dynamic sourcing setting see [Tomlin (2006)](https://doi.org/10.1287/mnsc.1060.0515).
-/

@[expose] public section

namespace MathEconLibExamples.BackupSupply

open MathEconLib.Probability

variable {Ω : Type*} [Fintype Ω] (π : FinDist Ω) (d p : Ω → ℝ)

/-- Expected shortfall cost at state-dependent output x, demand d and penalty p. -/
noncomputable def loss (x : Ω → ℝ) : ℝ :=
  π.expect fun w ↦ p w * max (d w - x w) 0

/-- Value of extra usable output b alongside existing supply x. -/
noncomputable def value (x b : Ω → ℝ) : ℝ :=
  π.expect fun w ↦ p w * min (b w) (max (d w - x w) 0)

/-- Only deliveries that meet otherwise unmet demand save penalty payments. -/
theorem avoided_loss (x b : Ω → ℝ) (hb : ∀ w, 0 ≤ b w) :
    loss π d p x - loss π d p (x + b) = value π d p x b := by
  unfold loss value
  rw [← FinDist.expect_sub]
  apply congrArg π.expect
  funext w
  rw [← mul_sub, Pi.add_apply]
  congr 1
  have h := hb w
  rcases le_total (d w) (x w) with h₁ | h₁
  · rw [max_eq_right (by linarith : d w - x w ≤ 0), min_eq_right h,
      max_eq_right (by linarith : d w - (x w + b w) ≤ 0), sub_zero]
  · rw [max_eq_left (sub_nonneg.mpr h₁)]
    rcases le_total (b w) (d w - x w) with h₂ | h₂
    · rw [min_eq_left h₂, max_eq_left (by linarith : 0 ≤ d w - (x w + b w))]
      linarith
    · rw [min_eq_right h₂, max_eq_right (by linarith : d w - (x w + b w) ≤ 0), sub_zero]

/-- The buyer breaks even at exactly the expected value of rescued deliveries. -/
theorem reserve_iff (x b : Ω → ℝ) (hb : ∀ w, 0 ≤ b w) (fee : ℝ) :
    fee + loss π d p (x + b) ≤ loss π d p x ↔ fee ≤ value π d p x b := by
  rw [← avoided_loss π d p x b hb, le_sub_iff_add_le]

/-- Extra existing supply can only lower the fee ceiling. -/
theorem diminishing (hp : ∀ w, 0 ≤ p w) {x y : Ω → ℝ} (h : x ≤ y) (b : Ω → ℝ) :
    value π d p y b ≤ value π d p x b := by
  exact π.expect_mono _ _ fun w ↦ mul_le_mul_of_nonneg_left
    (min_le_min_left _ (max_le_max (sub_le_sub_left (h w) _) le_rfl)) (hp w)

/-- If no individual addition strictly pays, no finite bundle of additions strictly pays.
No independence across suppliers is required. -/
theorem reject_bundle {I : Type*} (hp : ∀ w, 0 ≤ p w) (x : Ω → ℝ)
    (b : I → Ω → ℝ) (fee : I → ℝ) (S : Finset I)
    (hb : ∀ i ∈ S, ∀ w, 0 ≤ b i w) (hfee : ∀ i ∈ S, value π d p x (b i) ≤ fee i) :
    loss π d p x ≤ (∑ i ∈ S, fee i) + loss π d p (x + ∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hs : ∀ j ∈ S, ∀ w, 0 ≤ b j w := fun j hj ↦ hb j (Finset.mem_insert_of_mem hj)
    have prev := ih hs fun j hj ↦ hfee j (Finset.mem_insert_of_mem hj)
    have hx : x ≤ x + ∑ j ∈ S, b j :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun j hj ↦ hs j hj)
    have step := (diminishing π d p hp hx (b i)).trans (hfee i (Finset.mem_insert_self i S))
    rw [← avoided_loss π d p _ _ (hb i (Finset.mem_insert_self i S))] at step
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm (b i), ← add_assoc x]
    linarith only [prev, step]

/-- With equally likely states, two backups deliver one unit equally often. Only the
one delivering during the primary outage earns half the ten-unit penalty. -/
theorem equal_uptime :
    let prior := FinDist.mixture (⟨1 / 2, by constructor <;> norm_num⟩ : unitInterval)
      (FinDist.pure true) (FinDist.pure false)
    let worth := value prior (fun _ ↦ 1) (fun _ ↦ 10) (fun w ↦ if w then 1 else 0)
    worth (fun w ↦ if w then 1 else 0) = 0 ∧ worth (fun w ↦ if w then 0 else 1) = 5 := by
  norm_num [value, FinDist.expect_mixture, FinDist.expect_pure, smul_eq_mul]

end MathEconLibExamples.BackupSupply
