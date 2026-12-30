/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Transportation.BackupSupply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Buying a standby supplier and alternative port access together

At a buyer with existing supply x, the contracts separately deliver a and b.
An additional quantity c can be delivered only with both contracts, for example
when the backup supplier needs a berth to ship its remaining stock. The buyer can
discard surplus. All quantities share one joint law. Fees are additive.

This extends the additive-output case of BackupSupply. It takes deliverable quantities
as inputs, leaving routing and capacity feasibility to the model supplying them.
-/

@[expose] public section

namespace MathEconLibExamples.JointReserve

open MathEconLib.Probability MathEconLibExamples.BackupSupply

variable {Ω : Type*} [Fintype Ω] (π : FinDist Ω) (d p x a b c : Ω → ℝ)

/-- Penalty savings counted twice if the two standalone offers are valued separately. -/
noncomputable def overlap : ℝ :=
  value π d p x b - value π d p (x + a) b

/-- With nonnegative penalties and supply, the second contract can duplicate benefits. -/
theorem overlap_nonneg (hp : ∀ w, 0 ≤ p w) (ha : ∀ w, 0 ≤ a w) :
    0 ≤ overlap π d p x a b :=
  sub_nonneg.mpr (diminishing π d p hp (le_add_of_nonneg_right ha) b)

/-- Joint deliveries contribute only on the shortage left by both standalone deliveries.
Their contribution competes with overlap, even when the failures are correlated. -/
theorem interaction (ha : ∀ w, 0 ≤ a w) (hb : ∀ w, 0 ≤ b w) (hc : ∀ w, 0 ≤ c w) :
    value π d p x (a + b + c) - (value π d p x a + value π d p x b) =
      value π d p (x + a + b) c - overlap π d p x a b := by
  have hall : ∀ w, 0 ≤ (a + b + c) w :=
    fun w ↦ add_nonneg (add_nonneg (ha w) (hb w)) (hc w)
  unfold overlap
  rw [← avoided_loss π d p x _ hall, ← avoided_loss π d p x a ha,
    ← avoided_loss π d p (x + a + b) c hc, ← avoided_loss π d p (x + a) b hb,
    ← add_assoc x (a + b), ← add_assoc x a]
  linarith

/-- Having the supplier raises the port fee ceiling exactly when the extra joint
deliveries cover the benefits already captured by the supplier. -/
theorem complements_iff (ha : ∀ w, 0 ≤ a w) (hb : ∀ w, 0 ≤ b w) (hc : ∀ w, 0 ≤ c w) :
    value π d p x b ≤ value π d p x (a + b + c) - value π d p x a ↔
      overlap π d p x a b ≤ value π d p (x + a + b) c := by
  have h := interaction π d p x a b c ha hb hc
  constructor <;> intro h' <;> linarith only [h, h']

/-- To make the pair pay, the exclusive joint deliveries must cover overlap and both
standalone deficits. A negative deficit is a standalone surplus. -/
theorem pair_pays_iff (ha : ∀ w, 0 ≤ a w) (hb : ∀ w, 0 ≤ b w) (hc : ∀ w, 0 ≤ c w)
    (f g : ℝ) :
    f + g + loss π d p (x + (a + b + c)) ≤ loss π d p x ↔
      overlap π d p x a b + (f - value π d p x a) + (g - value π d p x b) ≤
        value π d p (x + a + b) c := by
  rw [reserve_iff π d p x (a + b + c)
    (fun w ↦ add_nonneg (add_nonneg (ha w) (hb w)) (hc w))]
  have h := interaction π d p x a b c ha hb hc
  constructor <;> intro h' <;> linarith only [h, h']

/-- In the disruption state only joint access delivers the unit. Otherwise either
contract can deliver it. The contracts strictly reinforce each other exactly above
a disruption probability of one half. -/
theorem reversal (q : unitInterval) :
    let prior := FinDist.mixture q (FinDist.pure true) (FinDist.pure false)
    let worth := value prior (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0)
    let single := fun w : Bool ↦ if w then (0 : ℝ) else 1
    let extra := fun w : Bool ↦ if w then (1 : ℝ) else 0
    worth single + worth single < worth (single + single + extra) ↔ 1 / 2 < (q : ℝ) := by
  norm_num [value, FinDist.expect_mixture, FinDist.expect_pure, smul_eq_mul]
  constructor <;> intro h <;> linarith

end MathEconLibExamples.JointReserve
