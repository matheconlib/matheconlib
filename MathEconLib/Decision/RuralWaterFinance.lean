/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module
public import Mathlib.Data.Nat.Basic

/-!
# Cost recovery for a rural water system

The grant, fixed cost and household charges use integer currency units over the same period.
A uniform tariff is capped by household affordability. The enrollment threshold is a cost
recovery test, assuming the stated number of connections can be served.
-/

@[expose] public section

namespace MathEconLib.Decision.RuralWaterFinance

/-- A uniform affordable tariff can cover the system costs together with the grant. -/
def Viable (fixed unitCost cap grant homes : ℕ) : Prop :=
  ∃ tariff ≤ cap, fixed + homes * unitCost ≤ grant + homes * tariff

/-- Truncated subtraction sets the grant to zero when tariffs cover all costs. -/
def minimumGrant (fixed unitCost cap homes : ℕ) : ℕ :=
  fixed + homes * unitCost - homes * cap

/-- Charging the ceiling witnesses sufficiency. Any lower tariff earns weakly less. -/
theorem viable_iff (fixed unitCost cap grant homes : ℕ) :
    Viable fixed unitCost cap grant homes ↔ minimumGrant fixed unitCost cap homes ≤ grant := by
  unfold minimumGrant
  constructor
  · rintro ⟨tariff, ht, h⟩
    have hm := Nat.mul_le_mul_left homes ht
    omega
  · intro h
    exact ⟨cap, Nat.le_refl _, by omega⟩

/-- Least enrollment for a positive contribution margin. A fully funded fixed cost
requires no tariff revenue. -/
def minimumHomes (fixed unitCost cap grant : ℕ) : ℕ :=
  if fixed ≤ grant then 0 else (fixed - grant - 1) / (cap - unitCost) + 1

/-- The last integer below the threshold fails, including for nondivisible costs. -/
theorem population_iff {unitCost cap : ℕ} (hm : unitCost < cap) (fixed grant homes : ℕ) :
    Viable fixed unitCost cap grant homes ↔ minimumHomes fixed unitCost cap grant ≤ homes := by
  have hs : homes * (cap - unitCost) + homes * unitCost = homes * cap := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hm)]
  rw [viable_iff]
  unfold minimumGrant minimumHomes
  split
  · omega
  · have hd : 0 < cap - unitCost := by omega
    have hdiv : (fixed - grant - 1) / (cap - unitCost) < homes ↔
        fixed - grant - 1 < homes * (cap - unitCost) := Nat.div_lt_iff_lt_mul hd
    omega

/-- There is an affordable system serving at least one home within the capacity limit
exactly when full enrollment can reach the break-even count and capacity is positive. -/
theorem capacity_iff {unitCost cap : ℕ} (hm : unitCost < cap) (fixed grant limit : ℕ) :
    (∃ n, 0 < n ∧ n ≤ limit ∧ Viable fixed unitCost cap grant n) ↔
      0 < limit ∧ minimumHomes fixed unitCost cap grant ≤ limit := by
  constructor
  · rintro ⟨n, hn, hl, hv⟩
    exact ⟨Nat.lt_of_lt_of_le hn hl, Nat.le_trans ((population_iff hm _ _ _).mp hv) hl⟩
  · rintro ⟨hl, hn⟩
    exact ⟨limit, hl, Nat.le_refl _, (population_iff hm _ _ _).mpr hn⟩

/-- A nonpositive margin requires a grant for the fixed cost and every operating deficit. -/
theorem deficit_iff {unitCost cap : ℕ} (hm : cap ≤ unitCost) (fixed grant homes : ℕ) :
    Viable fixed unitCost cap grant homes ↔ fixed + homes * (unitCost - cap) ≤ grant := by
  have hs : homes * (unitCost - cap) + homes * cap = homes * unitCost := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hm]
  rw [viable_iff]
  unfold minimumGrant
  omega

example : minimumHomes 101 3 8 10 = 19 ∧ minimumGrant 101 3 8 18 = 11 ∧
    minimumGrant 101 3 8 19 = 6 := by decide

example : minimumGrant 101 8 8 500 = 101 ∧ minimumGrant 101 9 8 500 = 601 := by decide

end MathEconLib.Decision.RuralWaterFinance
