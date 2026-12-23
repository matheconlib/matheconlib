/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import MathEconLib.Mechanism
public import MathEconLibTest.Mechanism.TwoTypeBuyer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Uniqueness of anchored payments: a failing and a holding case

One buyer has a low type, valuing the good at `0`, or a high type, valuing it at `2`, and buys only
at the high type. With the low type anchored at zero, the path potential from low to high is `2` and
the one from high to low is `0`. The high type can therefore be charged any amount in `[0, 2]`, and
the criterion rejects uniqueness, both for one agent and for DSIC mechanisms.

A constant outcome rule is the opposite case. On an arbitrary type space every misreport loss is
zero, so the zero schedule is the only implementing schedule that vanishes at the anchor. Two agents with constant outcome also illustrate that the charge offset without
normalization may depend on the other agent's report.
-/

@[expose] public section

open MathEconLib MathEconLib.Mechanism MathEconLib.Mechanism.DirectMechanism
open MathEconLib.Mechanism.DirectMechanism.Quasilinear

namespace MathEconLibTest.Mechanism.CyclicMonotonicityUniqueness

section TwoTypes

open TwoTypeBuyer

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

section OpponentOffsets

private abbrev Types (_ : Bool) := ℝ × ℝ
private def outcome (_ : Profile Types) : Unit := ()
private def zeroValue (_ : Bool) (_ : ℝ × ℝ) (_ : Unit) : ℝ := 0
private def anchor : Profile Types := fun _ ↦ (0, 0)
private def offset (i : Bool) (r : Profile Types) : ℝ := (r (!i)).1 + (r (!i)).2
private def unshifted : DirectMechanism Bool Types Unit := ⟨outcome, fun _ _ ↦ 0⟩
private def shifted : DirectMechanism Bool Types Unit := ⟨outcome, fun i r ↦ -offset i r⟩

private theorem isDSIC_unshifted : IsDSIC (.ofPrivate zeroValue) unshifted := by
  rw [isDSIC_ofPrivate_iff]
  simp [zeroValue, unshifted, Mechanism.payment]

private theorem isDSIC_shifted : IsDSIC (.ofPrivate zeroValue) shifted := by
  rw [isDSIC_ofPrivate_iff]
  intro i r t
  cases i <;> simp [zeroValue, shifted, offset, Mechanism.payment, Function.update]

private theorem sliceCM : SliceCyclicallyMonotone zeroValue outcome :=
  (exists_isDSIC_iff_sliceCyclicallyMonotone _ _).1 ⟨_, isDSIC_unshifted⟩

private theorem roundTrip (i : Bool) (r : Profile Types) (t : Types i) :
    Quiver.pathPotential (Quiver.Complete.weight
      (misreportLoss (zeroValue i) fun s ↦ outcome (Function.update r i s))) ⟨anchor i⟩ ⟨t⟩ +
    Quiver.pathPotential (Quiver.Complete.weight
      (misreportLoss (zeroValue i) fun s ↦ outcome (Function.update r i s))) ⟨t⟩ ⟨anchor i⟩ = 0 := by
  simpa only [outcome] using
    (existsUnique_payment_iff (cyclicallyMonotone_const (zeroValue i) ()) (anchor i)).1
      (existsUnique_payment_const (zeroValue i) () (anchor i)) t

/-- Zero charges at the anchor select a unique transfer on every slice. -/
example :
    ∃! τ : (i : Bool) → Profile Types → ℝ, IsDSIC (.ofPrivate zeroValue) ⟨outcome, τ⟩ ∧
      ∀ i (r : Profile Types), Mechanism.payment ⟨outcome, τ⟩ i (Function.update r i (anchor i)) = 0 :=
  (existsUnique_transfer_iff sliceCM anchor).2 roundTrip

/-- Without normalization the charge difference is the same along each own-report slice. -/
example (i : Bool) (r : Profile Types) :
    ∃ c : ℝ, (∀ t : Types i, shifted.payment i (Function.update r i t) =
        unshifted.payment i (Function.update r i t) + c) ∧ c = offset i r := by
  obtain ⟨c, hc⟩ := (forall_transfer_payment_eq_add_const_iff sliceCM anchor).2 roundTrip
    shifted.transfer unshifted.transfer isDSIC_shifted isDSIC_unshifted i r
  refine ⟨c, hc, ?_⟩
  have ht := hc (r i)
  simpa [shifted, unshifted, Function.update_eq_self] using ht.symm

/-- The difference need not be constant across opponents' reports. -/
example :
    ¬ ∃ c : ℝ, ∀ r : Profile Types, shifted.payment false r = unshifted.payment false r + c := by
  rintro ⟨c, hc⟩
  have h₀ := hc anchor
  have h₃ := hc (fun i ↦ if i then (1, 2) else (0, 0))
  norm_num [shifted, unshifted, offset, anchor] at h₀ h₃
  linarith

end OpponentOffsets

end MathEconLibTest.Mechanism.CyclicMonotonicityUniqueness
