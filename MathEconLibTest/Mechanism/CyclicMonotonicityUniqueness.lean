/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import MathEconLib.Mechanism
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Uniqueness of anchored payments: a failing and a holding case

One buyer has a low type, valuing the good at `0`, or a high type, valuing it at `2`, and buys only
at the high type. With the low type anchored at zero, the path potential from low to high is `2` and
the one from high to low is `0`. The high type can therefore be charged any amount in `[0, 2]`, and
the criterion rejects uniqueness, both for one agent and for DSIC mechanisms.

A constant outcome rule is the opposite case. On an arbitrary type space every misreport loss is
zero, so the zero schedule is the only implementing schedule that vanishes at the anchor.
-/

@[expose] public section

open MathEconLib MathEconLib.Mechanism MathEconLib.Mechanism.DirectMechanism
open MathEconLib.Mechanism.DirectMechanism.Quasilinear

namespace MathEconLibTest.Mechanism.CyclicMonotonicityUniqueness

section TwoTypes

/-- A purchase is worth `2` to the high type `true` and `0` to the low type `false`. No purchase
is worth `0`. -/
def value (t buy : Bool) : ℝ := if buy then (if t then 2 else 0) else 0

/-- Buy exactly at the high type. -/
def buyIfHigh (t : Bool) : Bool := t

/-- Charging `2` on purchase implements the rule. -/
theorem truthful_two (t s : Bool) :
    value t (buyIfHigh s) - (if s then 2 else 0) ≤
      value t (buyIfHigh t) - (if t then 2 else 0) := by
  cases t <;> cases s <;> norm_num [value, buyIfHigh]

theorem cyclicallyMonotone_buyIfHigh : CyclicallyMonotone value buyIfHigh :=
  (exists_payment_iff_cyclicallyMonotone _ _).1 ⟨_, truthful_two⟩

/-- The path potential from the low type to the high type is `2`. -/
theorem pathPotential_low_high :
    Quiver.pathPotential (Quiver.Complete.weight (misreportLoss value buyIfHigh))
      ⟨false⟩ ⟨true⟩ = 2 := by
  apply le_antisymm
  · refine (cyclicallyMonotone_buyIfHigh.pathPotential_le (Quiver.Complete.path true [] false)
      (Quiver.Complete.path false [] true)).trans_eq ?_
    norm_num [misreportLoss, value, buyIfHigh]
  · have := (isGreatest_payment cyclicallyMonotone_buyIfHigh false).2
      ⟨truthful_two, by simp⟩ true
    simpa using this

/-- The path potential from the high type to the low type is `0`. -/
theorem pathPotential_high_low :
    Quiver.pathPotential (Quiver.Complete.weight (misreportLoss value buyIfHigh))
      ⟨true⟩ ⟨false⟩ = 0 := by
  apply le_antisymm
  · refine (cyclicallyMonotone_buyIfHigh.pathPotential_le (Quiver.Complete.path false [] true)
      (Quiver.Complete.path true [] false)).trans_eq ?_
    norm_num [misreportLoss, value, buyIfHigh]
  · have hz : ∀ t s, value t (buyIfHigh s) - (0 : ℝ) ≤ value t (buyIfHigh t) - 0 := by
      intro t s
      cases t <;> cases s <;> norm_num [value, buyIfHigh]
    have := (isLeast_payment cyclicallyMonotone_buyIfHigh false).2 (And.intro hz rfl) true
    simpa using this

/-- With the low type charged zero, the high type can be charged exactly the amounts in
`[0, 2]`. -/
theorem high_charge_iff (c : ℝ) :
    (∃ p : Bool → ℝ, (∀ t s, value t (buyIfHigh s) - p s ≤ value t (buyIfHigh t) - p t) ∧
      p false = 0 ∧ p true = c) ↔ c ∈ Set.Icc 0 2 := by
  rw [exists_payment_eq_iff cyclicallyMonotone_buyIfHigh, pathPotential_low_high,
    pathPotential_high_low, neg_zero]

/-- The criterion rejects uniqueness of the schedule that charges the low type zero. -/
theorem not_existsUnique_payment :
    ¬ ∃! p : Bool → ℝ, (∀ t s, value t (buyIfHigh s) - p s ≤ value t (buyIfHigh t) - p t) ∧
      p false = 0 := by
  rw [existsUnique_payment_iff cyclicallyMonotone_buyIfHigh]
  intro h
  have := h true
  rw [pathPotential_low_high, pathPotential_high_low] at this
  norm_num at this

/-- The rule as a direct mechanism's outcome rule with one agent. -/
def rule (r : Unit → Bool) : Bool := buyIfHigh (r ())

theorem slice_rule (r : Unit → Bool) :
    (fun t ↦ rule (Function.update r () t)) = buyIfHigh := by
  funext t
  simp [rule]

theorem sliceCyclicallyMonotone_rule : SliceCyclicallyMonotone (fun _ ↦ value) rule := by
  intro i r
  change CyclicallyMonotone value fun t ↦ rule (Function.update r () t)
  rw [slice_rule]
  exact cyclicallyMonotone_buyIfHigh

/-- The criterion also rejects uniqueness of the DSIC transfers that charge the low type zero. -/
theorem not_existsUnique_transfer :
    ¬ ∃! τ : Unit → (Unit → Bool) → ℝ, IsDSIC (.ofPrivate fun _ ↦ value) ⟨rule, τ⟩ ∧
      ∀ i (r : Unit → Bool), Mechanism.payment ⟨rule, τ⟩ i (Function.update r i false) = 0 := by
  rw [existsUnique_transfer_iff (T := fun _ : Unit ↦ Bool) sliceCyclicallyMonotone_rule
    fun _ ↦ false]
  intro h
  have := h () (fun _ ↦ false) true
  simp only [slice_rule] at this
  rw [pathPotential_low_high, pathPotential_high_low] at this
  norm_num at this

end TwoTypes

section ConstantRule

variable {T O : Type*} (v : T → O → ℝ) (o : O)

theorem cyclicallyMonotone_const : CyclicallyMonotone v fun _ ↦ o :=
  (exists_payment_iff_cyclicallyMonotone _ _).1 ⟨fun _ ↦ 0, fun _ _ ↦ le_rfl⟩

/-- Under a constant rule on any type space, exactly one implementing schedule vanishes at the
anchor. -/
theorem existsUnique_payment_const (a : T) :
    ∃! p : T → ℝ, (∀ t s, v t o - p s ≤ v t o - p t) ∧ p a = 0 := by
  have h := cyclicallyMonotone_const v o
  refine (existsUnique_payment_iff h a).2 fun t ↦ ?_
  have h₁ := h.pathPotential_le (Quiver.Complete.path t [] a) (Quiver.Complete.path a [] t)
  have h₂ := h.pathPotential_le (Quiver.Complete.path a [] t) (Quiver.Complete.path t [] a)
  have h₃ := h.neg_le_pathPotential (Quiver.Complete.path t [] a)
  have h₄ := h.neg_le_pathPotential (Quiver.Complete.path a [] t)
  simp only [Quiver.Complete.addWeight_path_nil, misreportLoss, sub_self, neg_zero] at h₁ h₂ h₃ h₄
  linarith

end ConstantRule

end MathEconLibTest.Mechanism.CyclicMonotonicityUniqueness
