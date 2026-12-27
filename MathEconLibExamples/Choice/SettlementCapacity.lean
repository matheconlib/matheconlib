/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers

/-!
# Settlement and the value of released capacity

A provider has free slots and a ceiling on the face value of funded orders awaiting settlement.
A new booking is funded immediately. Already delivered orders awaiting buyer approval still
count against the ceiling. Approval removes exposure without restoring a physical slot.
Cancellation of an unfunded reservation restores slots without removing funded exposure.

The event conventions follow the direct orders in https://github.com/Svyable/space-economy
(src/clearinghouse.js). The exposure ceiling is a modeling assumption. A settlement record
alone does not verify a cash transfer. All units have the same positive integer price.
-/

@[expose] public section

namespace MathEconLib.Examples.Choice.SettlementCapacity

open MathEconLib.Preferences MathEconLib.Choice

/-- Quantities simultaneously satisfying both constraints. -/
def menu (free pending price limit : ℕ) : Set ℕ :=
  {q | q ≤ free ∧ (pending + q) * price ≤ limit}

/-- Remaining room for fully funded orders, measured in whole units. -/
def room (pending price limit : ℕ) := limit / price - pending

/-- Largest feasible booking when existing exposure is covered. -/
def booking (free pending price limit : ℕ) := min free (room pending price limit)

variable {free pending price limit : ℕ}

/-- Coverage of old orders ensures that the zero booking is feasible. -/
theorem mem_menu_iff (hp : 0 < price) (covered : pending * price ≤ limit) (q : ℕ) :
    q ∈ menu free pending price limit ↔ q ≤ booking free pending price limit := by
  have h := (Nat.le_div_iff_mul_le hp).mpr covered
  change q ≤ free ∧ (pending + q) * price ≤ limit ↔ _
  rw [← Nat.le_div_iff_mul_le hp]
  unfold booking room
  omega

/-- Any strictly increasing utility selects the same unique quantity. -/
theorem maximizers_eq (hp : 0 < price) (covered : pending * price ≤ limit)
    {u : ℕ → ℤ} (hu : StrictMono u) :
    maximizers (Preference.ofUtility u) (menu free pending price limit) =
      {booking free pending price limit} := by
  ext q
  change (q ∈ menu free pending price limit ∧
    ∀ b ∈ menu free pending price limit, u b ≤ u q) ↔ q = _
  have h := mem_menu_iff (free := free) hp covered
  constructor
  · rintro ⟨hq, best⟩
    exact le_antisymm ((h q).mp hq) (hu.le_iff_le.mp (best _ ((h _).mpr le_rfl)))
  · rintro rfl
    exact ⟨(h _).mpr le_rfl, fun b hb => hu.monotone ((h b).mp hb)⟩

/-- Settlement releases at most the unused physical headroom.
Here d counts delivered units whose settlement has just been approved. -/
theorem settlement_gain (hp : 0 < price) (covered : pending * price ≤ limit)
    {d : ℕ} (hd : d ≤ pending) :
    booking free (pending - d) price limit - booking free pending price limit =
      min d (free - room pending price limit) := by
  have := (Nat.le_div_iff_mul_le hp).mpr covered
  unfold booking room
  omega

/-- Releasing unfunded reservations helps only up to unused financial headroom. -/
theorem cancellation_gain (d : ℕ) :
    booking (free + d) pending price limit - booking free pending price limit =
      min d (room pending price limit - free) := by
  unfold booking
  omega

/-- If both constraints bind, either intervention alone is ineffective.
Together they release the smaller of the two quantities. -/
theorem joint_gain (hp : 0 < price) (covered : pending * price ≤ limit)
    (tight : free = room pending price limit) {d : ℕ} (hd : d ≤ pending) (c : ℕ) :
    booking (free + c) (pending - d) price limit - booking free pending price limit =
      min c d := by
  have := (Nat.le_div_iff_mul_le hp).mpr covered
  unfold booking room at *
  omega

/-- Three outstanding units at four each leave two slots of financial room.
The residual one currency unit cannot fund another slot. -/
example : booking 5 3 4 21 = 2 ∧ booking 5 1 4 21 = 4 ∧ booking 7 3 4 21 = 2 := by
  decide

/-- With both constraints tight a joint intervention increases the optimal quantity. -/
example : booking (2 + 2) (3 - 1) 4 21 - booking 2 3 4 21 = 1 :=
  joint_gain (by decide) (by decide) (by decide) (by decide) 2

end MathEconLib.Examples.Choice.SettlementCapacity
