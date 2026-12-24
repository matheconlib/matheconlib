/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Init
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linter.Style

/-!
# Comparison calendars and eligibility checks

The Boolean check records only adoption timing relative to a fixed anticipation
allowance. Economic no-anticipation restrictions remain separate assumptions.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.StaggeredDiD

/-- The target adopts at `g` between baseline `b` and follow-up `t`. With `a` periods of
possible anticipation, the target must be unaffected at baseline. The control must
be never treated or outside its anticipation window through follow-up. -/
structure Window where
  g : Int
  control : Option Int
  b : Int
  t : Int
  a : Nat
  before : b + a < g
  after : g ≤ t
  safe : ∀ k, control = some k → t + a < k

/-- A control cannot also be the target cohort. -/
theorem Window.distinct (w : Window) : w.control ≠ some w.g := by
  intro h
  have hs := w.safe w.g h
  have ht := w.after
  omega

namespace Comparison

/-- All units whose treatment cannot yet affect either observation under the bound `a`. -/
def notYet (t : Int) (a : Nat) : Option Int → Bool
  | none => true
  | some k => decide (t + a < k)

theorem notYet_safe (t : Int) (a : Nat) (k : Int) :
    notYet t a (some k) = true ↔ t + a < k := by simp [notYet]

/-- The Boolean eligibility check is exactly the calendar's control-safety condition. -/
theorem notYet_iff_safe (t : Int) (a : Nat) (control : Option Int) :
    notYet t a control = true ↔ ∀ k, control = some k → t + a < k := by
  cases control <;> simp [notYet]

/-- Eligibility at follow-up implies eligibility at every earlier date. -/
theorem notYet_of_le {s t : Int} (a : Nat) (control : Option Int) (hst : s ≤ t)
    (h : notYet t a control = true) : notYet s a control = true := by
  rw [notYet_iff_safe] at h ⊢
  intro k hk
  have ht := h k hk
  omega

end Comparison

/-- A comparison window's control passes the Boolean eligibility check. -/
theorem Window.notYet (w : Window) : Comparison.notYet w.t w.a w.control = true :=
  (Comparison.notYet_iff_safe w.t w.a w.control).2 w.safe

/-- Follow-up safety also gives control safety at any earlier observation date. -/
theorem Window.safe_at (w : Window) {s : Int} (hs : s ≤ w.t) (k : Int)
    (hk : w.control = some k) : s + w.a < k :=
  (Comparison.notYet_iff_safe s w.a w.control).1
    (Comparison.notYet_of_le w.a w.control hs w.notYet) k hk

end MathEconLib.Examples.Econometrics.StaggeredDiD
