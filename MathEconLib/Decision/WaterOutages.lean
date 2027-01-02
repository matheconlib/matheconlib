/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unreliable municipal water, household storage and tanker purchases

Amounts are incremental to normal tap service. A tank starts full in each event. The
household values missing water linearly and can buy any part of its remaining shortage.
Event weights can be probabilities or expected counts over the fee period. A tanker
payment is a household expense, while only real delivery costs enter aggregate welfare.
-/

@[expose] public section

namespace MathEconLib.Decision.WaterOutages

variable {K ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Cash paid for tanker deliveries plus the value of unmet need. -/
def burden (gap premium loss buy : K) : K :=
  premium * buy + loss * (gap - buy)

/-- The household can attain the cheaper of delivery and rationing on every unit. -/
theorem least_burden {gap : K} (hg : 0 ≤ gap) (premium loss : K) :
    IsLeast {z | ∃ b, 0 ≤ b ∧ b ≤ gap ∧ z = burden gap premium loss b}
      (min premium loss * gap) := by
  constructor
  · rcases le_total premium loss with h | h
    · exact ⟨gap, hg, le_rfl, by simp [burden, min_eq_left h]⟩
    · exact ⟨0, le_rfl, hg, by simp [burden, min_eq_right h]⟩
  · rintro _ ⟨b, hb, hd, rfl⟩
    unfold burden
    linarith only [mul_le_mul_of_nonneg_right (min_le_left premium loss) hb,
      mul_le_mul_of_nonneg_right (min_le_right premium loss) (sub_nonneg.mpr hd)]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Relative to full supply at real unit cost c, separate vendor margin from the
welfare loss on units not delivered. -/
theorem incidence (gap premium loss buy c : K) :
    burden gap premium loss buy - c * gap =
      (premium - c) * buy + (loss - c) * (gap - buy) := by
  unfold burden
  ring

/-- When real delivery cost is below the loss and the quoted premium exceeds it,
every privately optimal purchase leaves the entire shortage unmet. -/
theorem rationing_loss {gap premium loss buy c : K}
    (hp : loss < premium) (hc : c < loss) (hb : 0 ≤ buy)
    (ho : burden gap premium loss buy = min premium loss * gap) :
    buy = 0 ∧ burden gap premium loss buy - c * gap = (loss - c) * gap ∧
      (0 < (loss - c) * gap ↔ 0 < gap) := by
  rw [min_eq_right hp.le] at ho
  have hz : buy = 0 := by
    by_contra hn
    have h := mul_pos (sub_pos.mpr hp) (lt_of_le_of_ne hb (Ne.symm hn))
    unfold burden at ho
    linarith only [ho, h]
  refine ⟨hz, ?_, mul_pos_iff_of_pos_left (sub_pos.mpr hc)⟩
  rw [ho, sub_mul]

variable (s : Finset ι) (weight gap premium loss : ι → K)

/-- Optimized household loss without storage. Reliable taps eliminate this entire amount. -/
def outageCost : K := ∑ i ∈ s, weight i * (min (premium i) (loss i) * gap i)

/-- Avoided burden is capped separately in each outage. -/
def storageValue (capacity : K) : K :=
  ∑ i ∈ s, weight i * (min (premium i) (loss i) * min capacity (gap i))

omit [IsStrictOrderedRing K] in
/-- If the tank covers every outage, its gross value equals that of reliable taps. -/
theorem full_storage {capacity : K} (hc : ∀ i ∈ s, gap i ≤ capacity) :
    storageValue s weight gap premium loss capacity = outageCost s weight gap premium loss := by
  unfold storageValue outageCost
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [min_eq_right (hc i hi)]

/-- The total installed and refill charge breaks even exactly up to the avoided burden. -/
theorem investment_iff {capacity : K} (fee : K) :
    fee + (∑ i ∈ s, weight i * (min (premium i) (loss i) *
      (gap i - min capacity (gap i)))) ≤ outageCost s weight gap premium loss ↔
      fee ≤ storageValue s weight gap premium loss capacity := by
  unfold outageCost storageValue
  simp only [mul_sub, Finset.sum_sub_distrib]
  constructor <;> intro h <;> linarith

-- A four-unit interruption. The tank holds three units and prevents 18 of household loss.
example : burden (4 : ℚ) 9 6 0 - 2 * 4 = 16 ∧
    storageValue {true} (fun _ => (1 : ℚ)) (fun _ => 4) (fun _ => 9)
      (fun _ => 6) 3 = 18 := by
  norm_num [burden, storageValue]

end MathEconLib.Decision.WaterOutages
