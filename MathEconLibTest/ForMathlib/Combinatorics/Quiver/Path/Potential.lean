/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import MathEconLib.ForMathlib.Combinatorics.Quiver.Path.Potential
import Mathlib.Tactic.Linarith

/-!
# Potentials on a quiver that is not strongly connected

These clients import only the path-potential module. The quiver below has vertices `a`, `b` and
`c n` for every natural number `n`, with arrows `a ⟶ c n` of weight `-n` and `c n ⟶ b` of
weight zero. Its only closed paths are empty, so it has no negative cycle. It has no potential
either: a potential would need `φ b - φ a ≤ -n` for every `n`. The quiver is not strongly
connected, so the connectivity hypothesis of `Quiver.hasNoNegativeCycle_iff_exists_potential`
cannot be dropped for infinite quivers.
-/

@[expose] public section

namespace MathEconLibTest.ForMathlib.Quiver.Potential

/-- Two vertices `a` and `b`, joined through the vertices `c n`. -/
inductive Fan
  | a
  | b
  | c (n : ℕ)

instance : Quiver Fan where
  Hom
    | .a, .c _ => Unit
    | .c _, .b => Unit
    | _, _ => Empty

/-- The arrow `a ⟶ c n` weighs `-n`, and the arrows into `b` weigh zero. -/
def fanWeight {x y : Fan} (_ : x ⟶ y) : ℝ :=
  match x, y with
  | .a, .c n => -n
  | _, _ => 0

/-- Every arrow increases this rank. -/
def rank : Fan → ℕ
  | .a => 0
  | .c _ => 1
  | .b => 2

theorem rank_lt {x y : Fan} (e : x ⟶ y) : rank x < rank y := by
  cases x <;> cases y <;> first | (simp [rank]; done) | exact Empty.elim e

theorem rank_add_length_le {x y : Fan} (p : Quiver.Path x y) : rank x + p.length ≤ rank y := by
  induction p with
  | nil => simp
  | cons p e ih =>
    have := rank_lt e
    rw [Quiver.Path.length_cons]
    omega

theorem fan_hasNoNegativeCycle : Quiver.HasNoNegativeCycle fanWeight := by
  intro x p
  have := rank_add_length_le p
  rw [Quiver.Path.eq_nil_of_length_zero p (by omega), Quiver.Path.addWeight_nil]

theorem fan_not_exists_potential :
    ¬ ∃ φ : Fan → ℝ, ∀ {s t : Fan} (e : s ⟶ t), φ t - φ s ≤ fanWeight e := by
  rintro ⟨φ, hφ⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (φ .a - φ .b)
  have h₁ := hφ (s := .a) (t := .c n) ()
  have h₂ := hφ (s := .c n) (t := .b) ()
  simp only [fanWeight] at h₁ h₂
  linarith

theorem not_isStronglyConnected_fan : ¬ Quiver.IsStronglyConnected Fan := fun h ↦ by
  obtain ⟨p⟩ := h .b .a
  have := rank_add_length_le p
  simp [rank] at this

/-- Without strong connectivity, no negative cycle does not give a potential. -/
example : ¬ (Quiver.HasNoNegativeCycle fanWeight ↔
    ∃ φ : Fan → ℝ, ∀ {s t : Fan} (e : s ⟶ t), φ t - φ s ≤ fanWeight e) :=
  fun h ↦ fan_not_exists_potential (h.1 fan_hasNoNegativeCycle)

end MathEconLibTest.ForMathlib.Quiver.Potential

end
