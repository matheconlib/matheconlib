/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-! The bills 2t and 2 switch at 1. The crossing of 2t and 4+t at 4 is inactive. -/

set_option linter.privateModule false

open MathEconLib.Optimization.PriceFrontier

namespace PriceFrontierTest

private noncomputable def lines : Finset (ℝ × ℝ) := {(0, 2), (2, 0), (4, 1)}

private theorem switch : (1 : ℝ) ∈ breakpoints lines := by
  apply mem_breakpoints.mpr
  refine ⟨(0, 2), (2, 0), ?_, ?_, by norm_num⟩ <;>
    norm_num [Active, lines, bill]

private theorem unique_four {a : ℝ × ℝ} (h : Active lines 4 a) : a = (2, 0) := by
  have hle := h.2 (2, 0) (by simp [lines])
  have ha := h.1
  simp only [lines, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · norm_num [bill] at hle
  · rfl
  · norm_num [bill] at hle

example : bill (0, 2) 4 = bill (4, 1) 4 ∧ (4 : ℝ) ∉ breakpoints lines := by
  refine ⟨by norm_num [bill], fun h ↦ ?_⟩
  obtain ⟨a, b, ha, hb, he⟩ := mem_breakpoints.mp h
  rw [unique_four ha, unique_four hb] at he
  exact (lt_irrefl _ he)

example : ∃ a b δ, 0 < δ ∧
    (∀ h : ℝ, 0 ≤ h → h < δ → Active lines (1 - h) a ∧ Active lines (1 + h) b) ∧
    b.2 < a.2 := by
  obtain ⟨a, b, δ, hδ, h, _, hi⟩ := local_regimes (L := lines) (by simp [lines]) 1
  exact ⟨a, b, δ, hδ, h, hi.mp switch⟩

end PriceFrontierTest

section

open MathEconLib.Optimization.FiniteLP

variable {I R J : Type*} [Fintype I] [Fintype R] [Fintype J]
variable {A : Matrix R I ℝ} {S : Matrix J I ℝ} {c : I → ℝ}
variable {p : R → ℝ} {q : J → ℝ}

example (hp : Supports A S c p q) :
    ∃ F : Finset ((R → ℝ) × (J → ℝ)), F.Nonempty ∧
      F.card ≤ 2 ^ (Fintype.card R + Fintype.card I) ∧
      (∀ w ∈ F, Supports A S c w.1 w.2) ∧
      ∀ b d x, Balanced A b S d x →
        ∃ y, Balanced A b S d y ∧ ∃ w ∈ F,
          dotProduct c y = dotProduct b w.1 + dotProduct d w.2 :=
  finite_menu hp

example (hp : Supports A S c p q) (b u : R → ℝ) (d v : J → ℝ) :
    ∃ L : Finset (ℝ × ℝ), L.Nonempty ∧
      L.card ≤ 2 ^ (Fintype.card R + Fintype.card I) ∧
      (∀ l ∈ L, ∃ a e, Supports A S c a e ∧
        l = (dotProduct b a + dotProduct d e, dotProduct u a + dotProduct v e)) ∧
      ∀ (t : ℝ) x, Balanced A (b + t • u) S (d + t • v) x →
        ∃ y, Balanced A (b + t • u) S (d + t • v) y ∧
          (∀ z, Balanced A (b + t • u) S (d + t • v) z → dotProduct c z ≤ dotProduct c y) ∧
          ∀ l ∈ L, Active L t l ↔ dotProduct c y = bill l t :=
  frontier hp b u d v

example {b u : R → ℝ} {d v : J → ℝ} {t : ℝ} {x : I → ℝ}
    (hp : Supports A S c p q) (ht : 0 ≤ t)
    (hx : Balanced A (b + t • u) S (d + t • v) x)
    (ho : ∀ z, Balanced A (b + t • u) S (d + t • v) z → dotProduct c z ≤ dotProduct c x) :
    MathEconLib.Optimization.QuoteLifetime.ExactAt A S c b u p d v q t ↔
      dotProduct c x = bill (dotProduct b p + dotProduct d q,
        dotProduct u p + dotProduct v q) t :=
  exactAt_iff_bill hp ht hx ho

end
