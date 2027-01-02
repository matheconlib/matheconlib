/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Capital frontiers from affine output limits

Each index supplies an upper limit on output at a given budget. An active
limit is a cheapest bound, allowing ties. For a series plant the slope is
the reciprocal of the combined expansion price of a group of stages.
-/

@[expose] public section

namespace MathEconLibExamples.CapitalFrontier

variable {I : Type*}

/-- Output attainable under one limiting resource. -/
noncomputable def line (a b : I → ℝ) (i : I) (B : ℝ) : ℝ := a i * B + b i

/-- A binding limit certifies the frontier level at this budget. -/
def Active (a b : I → ℝ) (B q : ℝ) (i : I) : Prop :=
  q = line a b i B ∧ ∀ j, q ≤ line a b j B

variable {a b : I → ℝ} {B D E q r s : ℝ} {i j k : I}

/-- A finite nonempty collection has a binding constraint at every budget. -/
theorem exists_active (a b : I → ℝ) (B : ℝ)
    (D : Finset I) (hD : ∀ i, i ∈ D) (hn : D.Nonempty) :
    ∃ q i, Active a b B q i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image D
    (fun j ↦ line a b j B) hn
  exact ⟨_, i, rfl, fun j ↦ hi j (hD j)⟩

theorem unique (h : Active a b B q i) (g : Active a b B r j) : q = r :=
  le_antisymm (g.1 ▸ h.2 j : q ≤ r) (h.1 ▸ g.2 i : r ≤ q)

/-- Bounds from the two endpoints hold even when the limiting resource changes. -/
theorem change (h : Active a b B q i) (g : Active a b D r j) :
    a j * (D - B) ≤ r - q ∧ r - q ≤ a i * (D - B) := by
  have h₁ := h.1
  have h₂ := h.2 j
  have h₃ := g.1
  have h₄ := g.2 i
  unfold line at *
  constructor <;> linarith

theorem nondecreasing (ha : ∀ t, 0 ≤ a t) (h : Active a b B q i)
    (g : Active a b D r j) (hle : B ≤ D) : q ≤ r :=
  sub_nonneg.mp ((mul_nonneg (ha j) (sub_nonneg.mpr hle)).trans (change h g).1)

/-- Every choice of binding slopes falls weakly as the budget rises strictly. -/
theorem diminishing (h : Active a b B q i) (g : Active a b D r j) (hlt : B < D) :
    a j ≤ a i :=
  le_of_mul_le_mul_right ((change h g).1.trans (change h g).2) (sub_pos.mpr hlt)

/-- Exact finite change on a common binding piece. -/
theorem marginal (h : Active a b B q i) (g : Active a b D r i) :
    r - q = a i * (D - B) :=
  le_antisymm (change h g).2 (change h g).1

/-- The frontier lies above every chord. -/
theorem concave (h : Active a b B q i) (g : Active a b D r j)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (f : Active a b (t * B + (1 - t) * D) s k) : t * q + (1 - t) * r ≤ s := by
  rw [f.1]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (h.2 k) ht)
    (mul_le_mul_of_nonneg_left (g.2 k) (sub_nonneg.mpr hu))) ?_
  unfold line
  exact le_of_eq (by ring)

/-- A limit active at two budgets stays active throughout their interval. -/
theorem piece (h : Active a b B q i) (g : Active a b D r i)
    (lo : B ≤ E) (hi : E ≤ D) : Active a b E (line a b i E) i := by
  refine ⟨rfl, fun t ↦ ?_⟩
  have h₁ := h.1
  have h₂ := h.2 t
  have h₃ := g.1
  have h₄ := g.2 t
  unfold line at *
  rcases le_total (a i) (a t) with ha | ha
  · linarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr lo)]
  · linarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hi)]

end MathEconLibExamples.CapitalFrontier
