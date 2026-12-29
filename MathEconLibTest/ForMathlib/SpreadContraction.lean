/-
Copyright (c) 2026 Feng Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Feng Lin
-/
module

import MathEconLib

/-!
# Solutions up to additive constants: API pins and boundary cases

This client imports only the public `MathEconLib` umbrella. The pins restate the exact types, so a
missing export or a changed hypothesis turns this file red.

The examples show that the assumption `θ < 1` is needed and that the stopping rule cannot be
improved. `MathEconLibExamples/Spatial/Gravity/MatrixScaling.lean` applies the theorem for several
unknowns to blocks with different location types.
-/

-- This module only contains `example`s and private declarations.
set_option linter.privateModule false

open Filter MathEconLib.BirkhoffHopf MathEconLib.SpreadContraction Set

namespace MathEconLibTest.ForMathlib.SpreadContraction

universe uH uS

/-! ## Lemmas on the spread -/

example : ∀ {S : Type uS} (v : S → ℝ) (c : ℝ), spread (fun s ↦ v s + c) = spread v :=
  @spread_add_const

example : ∀ {S : Type uS} (v w : S → ℝ), spread (v - w) = spread (w - v) := @spread_sub_comm

example : ∀ {S : Type uS} {u v w : S → ℝ}, Bornology.IsBounded (range (u - v)) →
    Bornology.IsBounded (range (v - w)) → spread (u - w) ≤ spread (u - v) + spread (v - w) :=
  @spread_sub_le_add

example : ∀ {S : Type uS} {v w : S → ℝ}, Bornology.IsBounded (range v) →
    Bornology.IsBounded (range w) → Bornology.IsBounded (range (v - w)) := @isBounded_range_sub

/-! ## The domain -/

example {S : Type uS} (D : Set (S → ℝ)) :
    ShiftComplete D ↔ (∀ v ∈ D, Bornology.IsBounded (range v)) ∧
      (∀ v ∈ D, ∀ a : ℝ, (fun s ↦ v s - a) ∈ D) ∧
      ∀ (u : ℕ → S → ℝ) (v : S → ℝ), (∀ n, u n ∈ D) → TendstoUniformly u v atTop → v ∈ D :=
  ⟨fun h ↦ ⟨h.bounded, h.sub_const, h.uniform_limit⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

example : ∀ {S : Type uS} [Finite S], ShiftComplete (univ : Set (S → ℝ)) := @shiftComplete_univ

/-! ## Several unknowns -/

section System

variable {H : Type uH} [Fintype H] {S : H → Type uS} {D : ∀ k, Set (S k → ℝ)}
  {F : (∀ k, S k → ℝ) → ∀ k, S k → ℝ} {B : H → H → ℝ} {w : H → ℝ} {θ : ℝ}

example : (∀ k, ShiftComplete (D k)) → (∀ k, (D k).Nonempty) → ∀ o : ∀ k, S k,
    (∀ x, (∀ k, x k ∈ D k) → ∀ k, F x k ∈ D k) → (∀ k l, 0 ≤ B k l) → (∀ k, 0 < w k) →
    (∀ k, ∑ l, B k l * w l ≤ θ * w k) → 0 ≤ θ → θ < 1 →
    (∀ x y, (∀ k, x k ∈ D k) → (∀ k, y k ∈ D k) →
      ∀ k, spread (F x k - F y k) ≤ ∑ l, B k l * spread (x l - y l)) →
    ∃! z : ∀ k, S k → ℝ, (∀ k, z k ∈ D k) ∧
      ∀ k, z k (o k) = 0 ∧ ∀ s, F z k s = z k s + F z k (o k) :=
  existsUnique_eq_add_const_system

example : (∀ x, (∀ k, x k ∈ D k) → ∀ k, F x k ∈ D k) → (∀ k l, 0 ≤ B k l) →
    (∀ k, ∑ l, B k l * w l ≤ θ * w k) → 0 ≤ θ →
    (∀ x y, (∀ k, x k ∈ D k) → (∀ k, y k ∈ D k) →
      ∀ k, spread (F x k - F y k) ≤ ∑ l, B k l * spread (x l - y l)) →
    ∀ {z : ∀ k, S k → ℝ}, (∀ k, z k ∈ D k) → ∀ {c : H → ℝ}, (∀ k s, F z k s = z k s + c k) →
    ∀ {v : ∀ k, S k → ℝ}, (∀ k, v k ∈ D k) → ∀ {d : ℝ}, 0 ≤ d →
    (∀ k, spread (v k - z k) ≤ w k * d) →
    ∀ (n : ℕ) (k : H), spread (F^[n] v k - z k) ≤ θ ^ n * (w k * d) :=
  spread_iterate_sub_le_system

example : (∀ k, ∀ v ∈ D k, Bornology.IsBounded (range v)) →
    (∀ x, (∀ k, x k ∈ D k) → ∀ k, F x k ∈ D k) → (∀ k l, 0 ≤ B k l) → (∀ k, 0 < w k) →
    (∀ k, ∑ l, B k l * w l ≤ θ * w k) → θ < 1 →
    (∀ x y, (∀ k, x k ∈ D k) → (∀ k, y k ∈ D k) →
      ∀ k, spread (F x k - F y k) ≤ ∑ l, B k l * spread (x l - y l)) →
    ∀ {z : ∀ k, S k → ℝ}, (∀ k, z k ∈ D k) → ∀ {c : H → ℝ}, (∀ k s, F z k s = z k s + c k) →
    ∀ {v : ∀ k, S k → ℝ}, (∀ k, v k ∈ D k) → ∀ {d : ℝ}, (∀ k, spread (F v k - v k) ≤ w k * d) →
    ∀ k, spread (v k - z k) ≤ w k * (d / (1 - θ)) :=
  spread_sub_le_residual_system

example : (∀ k, ShiftComplete (D k)) → ∀ o : ∀ k, S k,
    (∀ x, (∀ k, x k ∈ D k) → ∀ k, F x k ∈ D k) →
    (∀ x y, (∀ k, x k ∈ D k) → (∀ k, y k ∈ D k) →
      ∀ k, spread (F x k - F y k) ≤ ∑ l, B k l * spread (x l - y l)) →
    ∀ {v : ∀ k, S k → ℝ}, (∀ k, v k ∈ D k) → ∀ n : ℕ,
    (fun x k s ↦ F x k s - F x k (o k))^[n] (fun k s ↦ v k s - v k (o k)) =
      fun k s ↦ F^[n] v k s - F^[n] v k (o k) :=
  iterate_anchored_eq_system

example : (∀ k, ∀ v ∈ D k, Bornology.IsBounded (range v)) → ∀ o : ∀ k, S k,
    (∀ x, (∀ k, x k ∈ D k) → ∀ k, F x k ∈ D k) → (∀ k l, 0 ≤ B k l) →
    (∀ k, ∑ l, B k l * w l ≤ θ * w k) → 0 ≤ θ →
    (∀ x y, (∀ k, x k ∈ D k) → (∀ k, y k ∈ D k) →
      ∀ k, spread (F x k - F y k) ≤ ∑ l, B k l * spread (x l - y l)) →
    ∀ {z : ∀ k, S k → ℝ}, (∀ k, z k ∈ D k) → (∀ k, z k (o k) = 0) →
    ∀ {c : H → ℝ}, (∀ k s, F z k s = z k s + c k) →
    ∀ {v : ∀ k, S k → ℝ}, (∀ k, v k ∈ D k) → ∀ {d : ℝ}, 0 ≤ d →
    (∀ k, spread (v k - z k) ≤ w k * d) →
    ∀ (n : ℕ) (k : H) (s : S k), |F^[n] v k s - F^[n] v k (o k) - z k s| ≤ θ ^ n * (w k * d) :=
  abs_anchored_iterate_sub_le_system

end System

/-! ## One unknown -/

section OneUnknown

variable {S : Type uS} {D : Set (S → ℝ)} {F : (S → ℝ) → S → ℝ} {k : ℝ}

example : ShiftComplete D → D.Nonempty → ∀ o : S, MapsTo F D D → 0 ≤ k → k < 1 →
    (∀ v ∈ D, ∀ w ∈ D, spread (F v - F w) ≤ k * spread (v - w)) →
    ∃! z : S → ℝ, z ∈ D ∧ z o = 0 ∧ ∀ s, F z s = z s + F z o :=
  existsUnique_eq_add_const

example [Finite S] : ∀ o : S, 0 ≤ k → k < 1 →
    (∀ v w, spread (F v - F w) ≤ k * spread (v - w)) →
    ∃! z : S → ℝ, z o = 0 ∧ ∀ s, F z s = z s + F z o :=
  existsUnique_eq_add_const_of_finite

example : MapsTo F D D → 0 ≤ k → (∀ v ∈ D, ∀ w ∈ D, spread (F v - F w) ≤ k * spread (v - w)) →
    ∀ {z : S → ℝ}, z ∈ D → ∀ {c : ℝ}, (∀ s, F z s = z s + c) → ∀ {v : S → ℝ}, v ∈ D →
    ∀ n : ℕ, spread (F^[n] v - z) ≤ k ^ n * spread (v - z) :=
  spread_iterate_sub_le

example : (∀ v ∈ D, Bornology.IsBounded (range v)) → MapsTo F D D → 0 ≤ k → k < 1 →
    (∀ v ∈ D, ∀ w ∈ D, spread (F v - F w) ≤ k * spread (v - w)) →
    ∀ {z : S → ℝ}, z ∈ D → ∀ {c : ℝ}, (∀ s, F z s = z s + c) → ∀ {v : S → ℝ}, v ∈ D →
    spread (v - z) ≤ spread (F v - v) / (1 - k) :=
  spread_sub_le_residual

example : ShiftComplete D → ∀ o : S, MapsTo F D D →
    (∀ v ∈ D, ∀ w ∈ D, spread (F v - F w) ≤ k * spread (v - w)) →
    ∀ {v : S → ℝ}, v ∈ D → ∀ n : ℕ,
    (fun x s ↦ F x s - F x o)^[n] (fun s ↦ v s - v o) = fun s ↦ F^[n] v s - F^[n] v o :=
  iterate_anchored_eq

example : (∀ v ∈ D, Bornology.IsBounded (range v)) → ∀ o : S, MapsTo F D D → 0 ≤ k →
    (∀ v ∈ D, ∀ w ∈ D, spread (F v - F w) ≤ k * spread (v - w)) →
    ∀ {z : S → ℝ}, z ∈ D → z o = 0 → ∀ {c : ℝ}, (∀ s, F z s = z s + c) →
    ∀ {v : S → ℝ}, v ∈ D → ∀ (n : ℕ) (s : S),
    |F^[n] v s - F^[n] v o - z s| ≤ k ^ n * spread (v - z) :=
  abs_anchored_iterate_sub_le

end OneUnknown

/-! ## The assumption `θ < 1`

Both maps below satisfy the estimate with the constant one. -/

/-- The identity satisfies the estimate with constant one, and has many anchored solutions. -/
example : (∀ v w : Fin 2 → ℝ, spread (id v - id w) ≤ 1 * spread (v - w)) ∧
    ¬ ∃! z : Fin 2 → ℝ, z 0 = 0 ∧ ∀ s, id z s = z s + id z 0 := by
  refine ⟨fun v w ↦ by simp, fun ⟨z, _, hu⟩ ↦ ?_⟩
  have h₀ := hu ![0, 0] (by simp)
  have h₁ := hu ![0, 1] (by simp)
  simpa using congrFun (h₀.trans h₁.symm) 1

/-- Add one at the second point. -/
private def addStep (v : Fin 2 → ℝ) : Fin 2 → ℝ := fun s ↦ v s + ![0, 1] s

/-- Adding a nonconstant function satisfies the estimate with constant one, and has no solution. -/
example : (∀ v w, spread (addStep v - addStep w) ≤ 1 * spread (v - w)) ∧
    ¬ ∃ (z : Fin 2 → ℝ) (c : ℝ), ∀ s, addStep z s = z s + c := by
  refine ⟨fun v w ↦ ?_, fun ⟨z, c, h⟩ ↦ ?_⟩
  · rw [show addStep v - addStep w = v - w by funext s; simp [addStep], one_mul]
  · have h₀ := h 0
    have h₁ := h 1
    simp only [addStep, Matrix.cons_val_zero, Matrix.cons_val_one] at h₀ h₁
    linarith

/-! ## The stopping rule is sharp -/

/-- Halve a function on two points and add one at the second point. -/
private noncomputable def halve (v : Fin 2 → ℝ) : Fin 2 → ℝ := fun s ↦ v s / 2 + ![0, 1] s

private theorem spread_fin_two (v : Fin 2 → ℝ) : spread v = |v 0 - v 1| := by
  refine le_antisymm (spread_le fun s t ↦ ?_)
    (abs_sub_le_spread (finite_range v).isBounded 0 1)
  fin_cases s <;> fin_cases t
  · simp
  · exact le_abs_self _
  · exact (le_abs_self _).trans (abs_sub_comm _ _).le
  · simp

private theorem spread_halve_sub_le (v w : Fin 2 → ℝ) :
    spread (halve v - halve w) ≤ 1 / 2 * spread (v - w) := by
  rw [spread_fin_two, spread_fin_two]
  refine le_of_eq ?_
  have e : (halve v - halve w) 0 - (halve v - halve w) 1 =
      1 / 2 * ((v - w) 0 - (v - w) 1) := by
    simp only [halve, Pi.sub_apply]
    ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- The solution with value zero at the first point is `(0, 2)`. From the guess zero, one update has
size one, so the rule gives the distance two, which is exact. -/
example : (∀ s, halve ![0, 2] s = ![0, 2] s + 0) ∧
    spread (halve 0 - 0) / (1 - 1 / 2) = 2 ∧ spread ((0 : Fin 2 → ℝ) - ![0, 2]) = 2 ∧
    spread ((0 : Fin 2 → ℝ) - ![0, 2]) ≤ spread (halve 0 - 0) / (1 - 1 / 2) := by
  have hz : ∀ s, halve ![0, 2] s = ![0, 2] s + 0 := by
    intro s; fin_cases s <;> norm_num [halve]
  refine ⟨hz, by rw [spread_fin_two]; norm_num [halve], by rw [spread_fin_two]; norm_num, ?_⟩
  exact spread_sub_le_residual (D := univ) (fun v _ ↦ (finite_range v).isBounded)
    (mapsTo_univ halve univ) (by norm_num) (by norm_num) (fun v _ w _ ↦ spread_halve_sub_le v w)
    (mem_univ _) hz (mem_univ _)

end MathEconLibTest.ForMathlib.SpreadContraction
