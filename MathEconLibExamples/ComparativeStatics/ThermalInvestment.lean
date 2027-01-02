/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ComparativeStatics.Topkis
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# When should insulation and refrigeration be bought together?

Each option supplies the same service. Savings are measured against doing nothing,
after resizing inventory and storage but before upgrade fees and electricity.
Insulation can reduce the load on a cooler while duplicating part of its avoided
capital cost. The same equipment fees apply singly and jointly. Energy quantities
are fixed within each design and the tariff is common over the planning horizon.
-/

@[expose] public section

namespace MathEconLibExamples.ThermalInvestment

open MathEconLib.ComparativeStatics MathEconLib.Preferences

noncomputable section

/-- Savings and cooling energy for the three alternatives to the baseline. -/
structure Design where
  passive : ℝ
  active : ℝ
  combined : ℝ
  bareEnergy : ℝ
  insulatedEnergy : ℝ

variable (d : Design) (I F t : ℝ)

/-- Net savings at insulation fee I, cooler fee F and electricity tariff t.
The first flag selects insulation and the second selects cooling. -/
def gain : Bool → Bool → ℝ
  | false, false => 0
  | true, false => d.passive - I
  | false, true => d.active - F - t * d.bareEnergy
  | true, true => d.combined - I - F - t * d.insulatedEnergy

/-- Extra value of insulation when the cooler is also installed. -/
def interaction : ℝ :=
  d.combined - d.passive - d.active + t * (d.bareEnergy - d.insulatedEnergy)

/-- The equipment charges cancel from the cross difference. -/
theorem difference :
    gain d I F t true true - gain d I F t false true -
      (gain d I F t true false - gain d I F t false false) = interaction d t := by
  simp only [gain, interaction]
  linarith

/-- When insulation saves power, the tariff at which the two upgrades switch
from substitutes to complements equals duplicated savings per energy unit saved. -/
theorem complements_iff (he : d.insulatedEnergy < d.bareEnergy) :
    0 < interaction d t ↔
      (d.passive + d.active - d.combined) / (d.bareEnergy - d.insulatedEnergy) < t := by
  rw [interaction, div_lt_iff₀ (sub_pos.mpr he)]
  constructor <;> intro h <;> linarith

/-- With nonnegative interaction, a weak or strict preference for insulation
persists when cooling is installed. -/
theorem singleCrossing (h : 0 ≤ interaction d t) :
    SingleCrossing fun y ↦ Preference.ofUtility (gain d I F t · y) := by
  apply singleCrossing_ofUtility_of_increasingDifferences (f := gain d I F t)
  intro x x' y y' hx hy
  rcases hx.eq_or_lt with rfl | hx
  · exact le_of_eq (add_comm _ _)
  rcases hy.eq_or_lt with rfl | hy
  · exact le_rfl
  have hb : ∀ a b : Bool, a < b → a = false ∧ b = true := by decide
  obtain ⟨rfl, rfl⟩ := hb x x' hx
  obtain ⟨rfl, rfl⟩ := hb y y' hy
  simp only [gain, interaction] at *
  linarith

/-- Both standalone projects strictly lose, but the combined project strictly wins. -/
def JointOnly : Prop :=
  gain d I F t true false < 0 ∧ gain d I F t false true < 0 ∧
    0 < gain d I F t true true

/-- The two standalone losses must together be smaller than the interaction. -/
theorem jointOnly_iff :
    JointOnly d I F t ↔ d.passive < I ∧ d.active - t * d.bareEnergy < F ∧
      (I - d.passive) + (F - (d.active - t * d.bareEnergy)) < interaction d t := by
  simp only [JointOnly, gain, interaction]
  constructor <;> rintro ⟨h, k, l⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- For nonnegative fees, even positive interaction may be insufficient if one
standalone operating surplus is negative. The positive parts give the sharp test. -/
theorem exists_fees_iff :
    (∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ JointOnly d a b t) ↔
      max 0 d.passive + max 0 (d.active - t * d.bareEnergy) <
        d.combined - t * d.insulatedEnergy := by
  simp only [JointOnly, gain]
  constructor
  · rintro ⟨a, b, ha, hb, hp, hc, hw⟩
    have hl := add_le_add (max_le ha (show d.passive ≤ a by linarith))
      (max_le hb (show d.active - t * d.bareEnergy ≤ b by linarith))
    linarith
  · intro h
    let P := max 0 d.passive
    let A := max 0 (d.active - t * d.bareEnergy)
    let e := (d.combined - t * d.insulatedEnergy - (P + A)) / 3
    have he : 0 < e := by unfold e P A; linarith
    have hp : 0 ≤ P := le_max_left _ _
    have ha : 0 ≤ A := le_max_left _ _
    have hp' : d.passive ≤ P := le_max_right _ _
    have ha' : d.active - t * d.bareEnergy ≤ A := le_max_right _ _
    refine ⟨P + e, A + e, by linarith, by linarith, by linarith, by linarith, ?_⟩
    unfold e P A
    linarith

/-- When both standalone operating surpluses are nonnegative, strict complementarity
is exactly the condition for some pair of nonnegative fees to give a joint-only win. -/
theorem exists_fees_of_nonneg (hp : 0 ≤ d.passive) (ha : 0 ≤ d.active - t * d.bareEnergy) :
    (∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ JointOnly d a b t) ↔ 0 < interaction d t := by
  rw [exists_fees_iff, max_eq_right hp, max_eq_right ha, interaction]
  constructor <;> intro h <;> linarith

/-- With fixed charges and positive energy use, only an intermediate tariff can
make the cooler alone lose and the joint design win. The interval may be empty. -/
theorem tariff_window (hb : 0 < d.bareEnergy) (hi : 0 < d.insulatedEnergy) :
    JointOnly d I F t ↔ d.passive < I ∧
      (d.active - F) / d.bareEnergy < t ∧ t < (d.combined - I - F) / d.insulatedEnergy := by
  rw [JointOnly, div_lt_iff₀ hb, lt_div_iff₀ hi]
  simp only [gain]
  constructor <;> rintro ⟨h, k, l⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- At tariff two, standalone losses are one and four and the joint gain is one.
At zero tariff the upgrades instead overlap by two. -/
theorem example_window :
    let a : Design := ⟨4, 8, 10, 5, 1⟩
    gain a 5 2 2 true false = -1 ∧ gain a 5 2 2 false true = -4 ∧ gain a 5 2 2 true true = 1 ∧
      interaction a 0 = -2 ∧ interaction a 2 = 6 ∧
      (∀ price, JointOnly a 5 2 price ↔ 6 / 5 < price ∧ price < 3) := by
  dsimp
  refine ⟨by norm_num [gain], by norm_num [gain], by norm_num [gain],
    by norm_num [interaction], by norm_num [interaction], fun price ↦ ?_⟩
  rw [tariff_window _ _ _ _ (by norm_num) (by norm_num)]
  norm_num

/-- At a high tariff the power saving makes the interaction strongly positive,
yet the pair cannot beat insulation alone even with a free cooler. -/
theorem costly_power :
    let a : Design := ⟨4, 8, 10, 5, 1⟩
    0 < interaction a 7 ∧
      (∀ i f, 0 ≤ f → gain a i f 7 true true < gain a i f 7 true false) ∧
      ¬ ∃ i f, 0 ≤ i ∧ 0 ≤ f ∧ JointOnly a i f 7 := by
  dsimp
  refine ⟨by norm_num [interaction], fun i f hf ↦ ?_, ?_⟩
  · simp only [gain]
    linarith
  · rw [exists_fees_iff]
    norm_num [max_def]

end

end MathEconLibExamples.ThermalInvestment
