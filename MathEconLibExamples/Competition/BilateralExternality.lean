/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Competition.BilateralBargaining
import Mathlib.Tactic.NormNum

/-!
# An externality with lossy compensation

An illustrative operating choice yields private benefit 4 and external harm 3.
The alternative yields zero to both. A half-delivery transfer cannot compensate
the affected party when nonoperation is the default, even though operation has
higher gross surplus. Frictionless transfers restore physical rights neutrality.
-/

@[expose] public section

noncomputable section

open MathEconLib.Competition.BilateralBargaining

namespace MathEconLib.Examples.BilateralExternality

/-- Private gain from operation. -/
def benefit (x : Bool) : ℝ := if x then 4 else 0

/-- The other party's net payoff, including the external loss. -/
def affected (x : Bool) : ℝ := if x then -3 else 0

/-- Operating is the unique gross-surplus maximizer. -/
theorem operating_welfare (x : Bool) :
    benefit x + affected x ≤ benefit true + affected true := by
  cases x <;> norm_num [benefit, affected]

/-- With friction, the socially preferable operation cannot be implemented
from the no-operation default. -/
theorem nonoperation_right_blocks :
    ¬ ImplementableAt (1 / 2) (1 / 2) benefit affected false true := by
  unfold ImplementableAt
  rw [implementable_iff (by norm_num) (by norm_num)]
  norm_num [benefit, affected]

/-- The operating entitlement makes operation individually rational at zero transfer. -/
theorem operation_right_allows :
    ImplementableAt (1 / 2) (1 / 2) benefit affected true true :=
  default_implementable _ _ _ _ _

/-- Under frictionless transfers, the efficient operation is implementable under either default. -/
theorem frictionless_operation (d : Bool) :
    ImplementableAt 1 1 benefit affected d true :=
  (frictionless_at_iff _ _ _ _).mpr (operating_welfare d)

/-- Exactly three to four units is the frictionless compensation range
from the no-operation default. -/
theorem compensation_range (t : ℝ) :
    LeftIR 1 (benefit true - benefit false) (affected true - affected false) t ↔
      3 ≤ t ∧ t ≤ 4 := by
  rw [left_interval_iff (by norm_num)]
  norm_num [benefit, affected]

/-- At 3/4 delivery, the entire surplus must be spent on transfer and the physical
change is possible only at the endpoint payment four. -/
theorem delivery_boundary (t : ℝ) :
    LeftIR (3 / 4) (benefit true - benefit false) (affected true - affected false) t ↔
      t = 4 := by
  rw [left_interval_iff (by norm_num)]
  norm_num [benefit, affected]
  exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩

/-- The closed feasibility boundary is not strict improvement for both. -/
theorem no_strict_at_boundary :
    ¬ StrictlyImplementable (3 / 4) (3 / 4) (benefit true - benefit false)
      (affected true - affected false) := by
  unfold StrictlyImplementable
  rw [left_strict_iff (by norm_num), left_strict_iff (by norm_num)]
  norm_num [benefit, affected]

end MathEconLib.Examples.BilateralExternality
