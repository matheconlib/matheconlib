/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Keeping three farms together

Transfers are unrestricted. A departing group can redistribute its outside earnings,
so it compares its total payment with its outside option. A retention grant is paid
only for full membership. An equipment upgrade, in contrast, is available to any group
on the same terms. All dollar amounts are illustrative annual savings over custom hire.
-/

@[expose] public section

namespace MathEconLib.Examples.FarmGrant

/-- The pot can be divided without a profitable singleton or pair departure.
The first three outside options are individual, the last three are for pairs. -/
def Stable (pot a b c ab ac bc : ℝ) : Prop :=
  ∃ x y z : ℝ, x + y + z = pot ∧ a ≤ x ∧ b ≤ y ∧ c ≤ z ∧
    ab ≤ x + y ∧ ac ≤ x + z ∧ bc ≤ y + z

/-- Every partition must be affordable. The three overlapping pairs impose one
additional constraint because each member occurs twice. These tests suffice. -/
theorem stable_iff (pot a b c ab ac bc : ℝ) :
    Stable pot a b c ab ac bc ↔
      a + b + c ≤ pot ∧ a + bc ≤ pot ∧ b + ac ≤ pot ∧ c + ab ≤ pot ∧
        ab + ac + bc ≤ 2 * pot := by
  constructor
  · rintro ⟨x, y, z, he, ha, hb, hc, hab, hac, hbc⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hs, h₁, h₂, h₃, hp⟩
    let x := min (pot - bc) (pot - b - c)
    have xa : a ≤ x := le_min (by linarith) (by linarith)
    have xu : x ≤ pot - bc := min_le_left _ _
    have xv : x ≤ pot - b - c := min_le_right _ _
    have xl : ab + ac - pot ≤ x := le_min (by linarith) (by linarith)
    let y := min (pot - ac) (pot - x - c)
    have yb : b ≤ y := le_min (by linarith) (by linarith)
    have yu : y ≤ pot - ac := min_le_left _ _
    have yv : y ≤ pot - x - c := min_le_right _ _
    have yl : ab - x ≤ y := le_min (by linarith) (by linarith)
    exact ⟨x, y, pot - x - y, by linarith, xa, yb, by linarith, by linarith,
      by linarith, by linarith⟩

/-- With identical nonnegative pair earnings and no individual profit, half the
sum of the three pair claims is the binding payout requirement. -/
theorem pair_threshold {pair : ℝ} (h : 0 ≤ pair) (pot : ℝ) :
    Stable pot 0 0 0 pair pair pair ↔ 3 * pair ≤ 2 * pot := by
  rw [stable_iff]
  constructor
  · rintro ⟨_, _, _, _, hp⟩
    linarith
  · intro hp
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Three sixty-acre farms save ten dollars per timely acre and pay seven hundred
for a machine. Each singleton hires out. A pair can serve at most 120 acres. -/
def Retained (cap grant : ℝ) : Prop :=
  let pair := 10 * min 120 cap - 700
  Stable (10 * min 180 cap - 700 + grant) 0 0 0 pair pair pair

/-- From 100 through 120 acres a larger machine increases the retention grant
required. Beyond 120 only the full group benefits from additional capacity. -/
theorem grant_iff {cap : ℝ} (hlo : 100 ≤ cap) (hhi : cap ≤ 180) (grant : ℝ) :
    Retained cap grant ↔
      (if cap ≤ 120 then 5 * cap - 350 else 1450 - 10 * cap) ≤ grant := by
  simp only [Retained]
  have hp : 0 ≤ 10 * min 120 cap - 700 := by
    have hm : (100 : ℝ) ≤ min 120 cap := le_min (by norm_num) hlo
    linarith
  rw [pair_threshold hp, min_eq_right hhi]
  split
  · rename_i h
    rw [min_eq_right h]
    constructor <;> intro ht <;> linarith
  · rename_i h
    rw [min_eq_left ((lt_of_not_ge h).le)]
    constructor <;> intro ht <;> linarith

/-- The original machine requires exactly 150 dollars of support at minimum. -/
theorem original_grant (grant : ℝ) : Retained 100 grant ↔ 150 ≤ grant := by
  rw [grant_iff (by norm_num : (100 : ℝ) ≤ 100) (by norm_num)]
  norm_num

/-- Without a grant, the capacity cutoff is 145 acres, below the full 180. -/
theorem capacity_iff {cap : ℝ} (hlo : 100 ≤ cap) (hhi : cap ≤ 180) :
    Retained cap 0 ↔ 145 ≤ cap := by
  rw [grant_iff hlo hhi]
  split <;> constructor <;> intro h <;> linarith

end MathEconLib.Examples.FarmGrant
