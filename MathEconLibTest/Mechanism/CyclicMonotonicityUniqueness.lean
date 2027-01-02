/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak, Yuanhongde Wang,
Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Yuanhongde Wang,
Ruy Jose Guerra Barretto de Queiroz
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

-- Exact observations 0 and 4 overshoot the feasible spread by 2.
example : paymentViolation value buyIfHigh (Finset.univ_nonempty (α := Bool))
    (fun b => if b then 4 else 0) (fun b => if b then 4 else 0) / 2 = 1 := by
  obtain ⟨s, _, t, _, hst⟩ := exists_paymentViolation_pair (v := value) (f := buyIfHigh)
    (Finset.univ_nonempty (α := Bool)) (fun b => if b then 4 else 0) (fun b => if b then 4 else 0)
  have h := (isLeast_symmetric_payment_relaxation Finset.univ_nonempty
    (fun b => if b then 4 else 0) (fun b => if b then 4 else 0) cyclicallyMonotone_buyIfHigh).1
  obtain ⟨p, hp, hpS⟩ := h.2
  apply le_antisymm
  · rw [hst]
    cases s <;> cases t <;> norm_num [pathPotential_low_high, pathPotential_high_low,
      cyclicallyMonotone_buyIfHigh.pathPotential_self]
  · have hx := hp true false
    norm_num [value, buyIfHigh] at hx
    have h₁ := (hpS true (Finset.mem_univ _)).1
    have h₀ := (hpS false (Finset.mem_univ _)).2
    simp only [ite_true, Bool.false_eq_true, ite_false] at h₁ h₀
    linarith only [hx, h₁, h₀]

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

/- A buyer with marginal value 0, 1 or 2 receives the corresponding quality.
Only the extreme reports are regulated. The direct deviation allows a price gap of 4,
but the unconstrained middle quality lowers the largest gap to 1 + 2 = 3.
With the low price capped at 1, a high price floor of 4 is feasible but 5 is not. -/
example (c : ℝ) :
    let q : Option Bool → ℝ := fun t ↦ match t with
      | none => 0
      | some false => 1
      | some true => 2
    let v := fun t x ↦ q t * x
    let lower := fun t : Option Bool ↦ if t = none then (0 : ℝ) else c
    let upper := fun t : Option Bool ↦ if t = none then (1 : ℝ) else 5
    (∃ p : Option Bool → ℝ, (∀ t s, v t (q s) - p s ≤ v t (q t) - p t) ∧
      ∀ t ∈ ({none, some true} : Set (Option Bool)), p t ∈ Set.Icc (lower t) (upper t)) ↔
      c ≤ 4 := by
  intro q v lower upper
  let p : Option Bool → ℝ := fun t ↦ match t with
    | none => 0
    | some false => 1
    | some true => 3
  have hp : ∀ t s, v t (q s) - p s ≤ v t (q t) - p t := by
    rintro (_ | (_ | _)) (_ | (_ | _)) <;> norm_num [p, v, q]
  have h := (exists_payment_iff_cyclicallyMonotone v q).1 ⟨p, hp⟩
  rw [exists_payment_mem_Icc_iff h]
  constructor
  · intro H
    have hgap := (H none (by simp) (some true) (by simp)).trans
      (h.pathPotential_le (Quiver.Complete.path (some true) [] none)
        (Quiver.Complete.path none [some false] (some true)))
    norm_num [lower, upper, misreportLoss, v, q] at hgap
    linarith
  · intro hc s hs t ht
    have hb := (exists_payment_eq_iff h s t (p t - p s)).1
      ⟨fun x ↦ p x - p s, by intro x y; linarith [hp x y], sub_self _, rfl⟩
    refine le_trans ?_ hb.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
      norm_num [lower, upper, p] <;> linarith

/- Under a constant allocation every positive report s has the ceiling s. No ceiling is
smallest, but the greatest tariff charges zero even at unregulated reports. -/
example {O : Type*} (v : ℝ → O → ℝ) (o : O) :
    let tariffs := {p : ℝ → ℝ | (∀ t s, v t o - p s ≤ v t o - p t) ∧
      ∀ t ∈ Set.Ioi (0 : ℝ), p t ∈ Set.Icc (-1) t}
    IsGreatest tariffs (fun _ ↦ 0) := by
  intro tariffs
  have h := cyclicallyMonotone_const v o
  let z : ℝ → ℝ := fun _ ↦ 0
  have hzero : ∀ t s, v t o - z s ≤ v t o - z t := fun _ _ ↦ le_rfl
  have hS : (Set.Ioi (0 : ℝ)).Nonempty := ⟨1, zero_lt_one⟩
  have hmax := isGreatest_payment_mem_Icc h hS (fun _ ↦ -1) id (by
    intro s hs t _
    apply le_trans _ ((isGreatest_payment h s).2 ⟨hzero, rfl⟩ t)
    change -1 - s ≤ 0
    change 0 < s at hs
    linarith)
  obtain ⟨p, hp⟩ : ∃ p, IsGreatest tariffs p := ⟨_, hmax⟩
  suffices p = (fun _ ↦ 0) by rwa [this] at hp
  funext t
  refine le_antisymm ?_ (hp.2 ⟨hzero, fun s hs ↦ ⟨by norm_num, le_of_lt hs⟩⟩ t)
  by_contra! hpos
  have hhalf := (hp.1.2 (p t / 2) (half_pos hpos)).2
  linarith [hp.1.1 t (p t / 2)]

end MathEconLibTest.Mechanism.CyclicMonotonicityUniqueness
